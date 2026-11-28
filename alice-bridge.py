#!/usr/bin/env python3
"""Line-in (USB-звуковая карта) -> HDMI с автовключением ресивера по HDMI-CEC.

Звук с line-in постоянно транслируется на HDMI. Когда после паузы появляется
сигнал (Алиса начала играть), ресивер включается и переключается на вход малины
(CEC Set Stream Path). После OFF_SEC тишины ресивер уходит в standby, если за это
время никто другой не стал активным источником.
Ресивер, который уже был включён (слушают другой вход), не перехватывается и не
выключается. Если во время сессии громкость ресивера поменяли вручную — ресивером
пользуются, standby тоже не отправляется.
Настройки: /etc/default/alice-bridge или веб-интерфейс http://<адрес малины>/
(порт WEB_PORT): основные настройки применяются сразу, без перезапуска сервиса,
и записываются в тот же файл.
"""
import array
import collections
import glob
import http.server
import json
import math
import os
import re
import shutil
import socket
import subprocess
import threading
import time


def env(name, default):
    return os.environ.get(name, default)


CAPTURE = env("CAPTURE", "auto")                  # auto = HiFiBerry, иначе USB-карта, иначе любая с записью
PLAYBACK = env("PLAYBACK", "auto")                # auto = первая HDMI-карта
RATE = int(env("RATE", "48000"))
ON_DB = float(env("ON_DB", "-45"))                # порог сигнала, dBFS (пик)
ON_SEC = float(env("ON_SEC", "0.3"))              # сколько держится сигнал до включения
REARM_SEC = float(env("REARM_SEC", "10"))         # пауза, после которой сигнал снова включает ресивер
OFF_SEC = float(env("OFF_SEC", "900"))            # тишина до standby
STANDBY = env("STANDBY", "1") == "1"
WAKE_TV = env("WAKE_TV", "0") == "1"              # будить ли ТВ (логический адрес 0)
CEC_DEV = env("CEC_DEV", "/dev/cec0")
RECEIVER_LA = env("RECEIVER_LA", "5")             # 5 = Audio System
OSD_NAME = env("OSD_NAME", "Alice")
VOLUME_DB = env("VOLUME_DB", "")                  # громкость ресивера в дБ как на дисплее, пусто = не трогать
WATCHDOG_SEC = float(env("WATCHDOG_SEC", "30"))   # как часто проверять, что ресивер включён, пока играет Алиса (0 = не проверять)
# Шкала «CEC 0-100 -> дБ на дисплее». Здесь только начальные значения: дальше шкала
# хранится в калибровке (CAL) и правится в веб-интерфейсе. RX-V371: дБ ≈ CEC - 81.
VOL_MIN_DB = float(env("VOL_MIN_DB", "-81"))
VOL_MAX_DB = float(env("VOL_MAX_DB", "19"))
AUTO_CALIBRATE = env("AUTO_CALIBRATE", "1") == "1"   # автокалибровка при первом запуске и смене ресивера
CAL_FILE = env("CAL_FILE", "/var/lib/alice-bridge/calibration.json")
DEBUG = env("DEBUG", "0") == "1"                  # уровень сигнала в журнал раз в секунду
# 1 = звук с line-in передаётся на ресивер по HDMI. 0 = только следить за сигналом:
# для ресиверов, у которых к HDMI-входу привязан аналоговый вход и Алиса подключена
# к нему напрямую (как у нас на RX-V371, Audio In = AUDIO2).
HDMI_AUDIO = env("HDMI_AUDIO", "1") == "1"
WEB_PORT = int(env("WEB_PORT", "80"))             # порт веб-интерфейса, 0 = выключен
WEB_VOL_LIMIT_DB = float(env("WEB_VOL_LIMIT_DB", "0"))   # выше этой громкости Алисы через веб не поставить
CONFIG_FILE = env("CONFIG_FILE", "/etc/default/alice-bridge")   # куда веб-интерфейс пишет настройки

CHUNK_FRAMES = RATE // 20                         # 50 мс
CHUNK_BYTES = CHUNK_FRAMES * 4                    # S16_LE, стерео

log_buf = collections.deque(maxlen=300)           # последние строки журнала для веб-интерфейса


def log(*a):
    line = " ".join(str(x) for x in (time.strftime("%H:%M:%S"), *a))
    log_buf.append(line)
    print(line, flush=True)


# ---------------------------------------------------------------- калибровка под ресивер и ТВ
# Всё, что зависит от конкретной пары «ресивер + ТВ». Значения по умолчанию сняты на
# Yamaha RX-V371 + LG. Автокалибровка (calibrate) перемеряет их на подключённых
# устройствах; любое значение можно поправить вручную в веб-интерфейсе.
POWER_METHODS = ("power-on-function", "sam", "power")   # чем будить ресивер
SWITCH_METHODS = ("stream-path", "active-source")       # чем переключать его на малину
CAL_DEFAULTS = {
    "power_on_method": "power-on-function",  # кнопка «включить»; sam = запрос System Audio Mode; power = кнопка-переключатель
    "power_wait_sec": 20.0,       # сколько ждать, пока ресивер сообщит «включён»
    "volume_wait_sec": 30.0,      # сколько ждать ответа о громкости после включения (перестройка HDMI)
    # stream-path: LG запоминает Active Source даже в standby и потом включается на малине,
    # а Set Stream Path ТВ игнорирует. active-source — для ресиверов, которым он нужен.
    "switch_method": "stream-path",
    "use_sam": True,              # запрашивать System Audio Mode (без него Yamaha отдаёт звук на ТВ)
    "volume_control": True,       # ресивер сообщает громкость и слушается кнопок
    "abs_volume": False,          # ресивер понимает Set Audio Volume Level (CEC 2.0) — громкость одним сообщением
    "vol_step": 0.52,             # единиц шкалы CEC на одно нажатие (Yamaha: 0.5 дБ)
    # серия из N «нажато» без отпускания (зажатая кнопка) -> максимум единиц; замер RX-V371
    "hold_table": [[10, 4], [15, 9], [20, 17], [25, 32]],
    "vol_min_db": VOL_MIN_DB,     # дБ на дисплее при CEC = 0
    "vol_max_db": VOL_MAX_DB,     # дБ на дисплее при CEC = 100
    "tv_power_reply": True,       # ТВ в standby отвечает на запрос питания (нет — молчание значит «выключен»)
    "receiver_vendor": "", "receiver_name": "", "tv_vendor": "", "calibrated_at": 0,
}
CAL_SPEC = {   # что можно править вручную: ключ -> (тип, ...)
    "power_on_method": ("choice", POWER_METHODS),
    "power_wait_sec": ("float", 3, 120),
    "volume_wait_sec": ("float", 3, 180),
    "switch_method": ("choice", SWITCH_METHODS),
    "use_sam": ("bool",),
    "volume_control": ("bool",),
    "abs_volume": ("bool",),
    "vol_step": ("float", 0.05, 20),
    "hold_table": ("table",),
    "vol_min_db": ("float", -200, 100),
    "vol_max_db": ("float", -200, 100),
    "tv_power_reply": ("bool",),
}
CAL = json.loads(json.dumps(CAL_DEFAULTS))


def parse_hold_table(v):
    """«10:4, 15:9» или [[10, 4], [15, 9]] -> отсортированный список [нажатий, единиц]."""
    if isinstance(v, str):
        v = [p.split(":") for p in re.split(r"[,;\s]+", v.strip()) if p]
    if not isinstance(v, list) or len(v) > 8:
        raise ValueError("таблица удержаний: до 8 пар «нажатий:единиц» через запятую")
    table = []
    for pair in v:
        try:
            n, units = int(pair[0]), float(pair[1])
            if len(pair) != 2 or not (2 <= n <= 60 and 1 <= units <= 100):
                raise ValueError
        except (ValueError, TypeError, IndexError):
            raise ValueError("таблица удержаний: пары «нажатий:единиц», нажатий 2–60, единиц 1–100")
        table.append([n, units])
    return sorted(table)


def check_cal(data, info=False):
    """Проверить значения калибровки (из веба или из файла). info=True — принять и
    служебные поля, которые пишет сама автокалибровка."""
    new = {}
    for key, spec in CAL_SPEC.items():
        if key not in data:
            continue
        v = data[key]
        if spec[0] == "bool":
            if not isinstance(v, bool):
                raise ValueError("%s: нужно true или false" % key)
        elif spec[0] == "choice":
            if v not in spec[1]:
                raise ValueError("%s: допустимо %s" % (key, ", ".join(spec[1])))
        elif spec[0] == "table":
            v = parse_hold_table(v)
        else:
            if isinstance(v, bool):
                raise ValueError("%s: нужно число" % key)
            try:
                v = float(v)
            except (TypeError, ValueError):
                raise ValueError("%s: нужно число" % key)
            if not (math.isfinite(v) and spec[1] <= v <= spec[2]):
                raise ValueError("%s: допустимо от %g до %g" % (key, spec[1], spec[2]))
        new[key] = v
    if new.get("vol_min_db", CAL["vol_min_db"]) >= new.get("vol_max_db", CAL["vol_max_db"]):
        raise ValueError("шкала громкости: минимум должен быть меньше максимума")
    if info:
        for key in ("receiver_vendor", "receiver_name", "tv_vendor"):
            if isinstance(data.get(key), str):
                new[key] = data[key][:64]
        if isinstance(data.get("calibrated_at"), (int, float)):
            new["calibrated_at"] = int(data["calibrated_at"])
    return new


def load_cal():
    """True, если файл калибровки есть (устройства уже калибровали или настраивали руками)."""
    try:
        with open(CAL_FILE, encoding="utf-8") as f:
            CAL.update(check_cal(json.load(f), info=True))
        return True
    except FileNotFoundError:
        return False
    except Exception as e:
        log("калибровка: файл %s не прочитан (%s) — беру значения по умолчанию" % (CAL_FILE, e))
        return True   # файл есть, но испорчен: не запускать автокалибровку самовольно


def save_cal():
    os.makedirs(os.path.dirname(CAL_FILE), exist_ok=True)
    tmp = CAL_FILE + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(CAL, f, ensure_ascii=False, indent=1)
    os.replace(tmp, CAL_FILE)


# ---------------------------------------------------------------- CEC
cec_lock = threading.Lock()
state = {"we_are_source": False}


def cec(*args):
    with cec_lock:
        try:
            r = subprocess.run(["cec-ctl", "-d", CEC_DEV, *args],
                               capture_output=True, text=True, timeout=10)
            return r.stdout
        except Exception as e:
            log("cec error:", e)
            return ""


def phys_addr():
    m = re.search(r"Physical Address\s*:\s*([0-9a-f.]+)", cec(), re.I)
    return m.group(1) if m else "f.f.f.f"


def cec_setup():
    cec("--playback", "-o", OSD_NAME)


def our_addr_behind_receiver():
    """Наш физический адрес за ресивером. Пока ресивер в standby, он пропускает HDMI
    насквозь и адрес другой (напр. 1.0.0.0); после включения — меняется на 3.1.0.0.
    Ждём, пока наш адрес окажется «под» адресом ресивера."""
    for _ in range(15):
        m = re.search(r"phys-addr:\s*([0-9a-f.]+)", cec("--to", RECEIVER_LA, "--give-physical-addr"))
        pa = phys_addr()
        if m and not pa.startswith("f"):
            prefix = m.group(1).split(".0")[0] + "."
            if pa.startswith(prefix) and pa != m.group(1):
                return pa
        time.sleep(1)
    return None


def cec_field(out, name):
    """Значение поля «name: ...» из ответа cec-ctl."""
    m = re.search(r"\b%s:\s*(.+)" % re.escape(name), out)
    return m.group(1).strip() if m else None


def rcv_power():
    """Питание ресивера: on / standby / to-on / to-standby; None — не ответил."""
    p = cec_field(cec("--to", RECEIVER_LA, "--give-device-power-status"), "pwr-state")
    return p.split(" ")[0] if p else None


def tv_is_on():
    """True/False; None — ТВ не ответил. Если ТВ в standby не отвечает вовсе
    (CAL tv_power_reply = False), молчание считается «выключен»."""
    p = cec_field(cec("--to", "0", "--give-device-power-status"), "pwr-state")
    if not p:
        return None if CAL["tv_power_reply"] else False
    return p.split(" ")[0] in ("on", "to-on")


def power_on_cmd(method, pa=None, first=True):
    """Разбудить ресивер выбранным способом. first=False — повтор в цикле ожидания."""
    if method == "sam":
        cec("--to", RECEIVER_LA, "--system-audio-mode-request", "phys-addr=" + (pa or phys_addr()))
    elif method == "power":
        if first:   # кнопка-переключатель: повторное нажатие выключило бы ресивер
            press("power")
    else:
        press("power-on-function")


def switch_to(pa):
    """Переключить ресивер на вход с физическим адресом pa."""
    if CAL["switch_method"] == "active-source":
        cec("--to", "15", "--active-source", "phys-addr=" + pa)
    else:
        cec("--to", "15", "--set-stream-path", "phys-addr=" + pa)


def remember_our_pa(pa):
    state["our_pa"] = pa
    try:
        os.makedirs(os.path.dirname(OUR_PA_FILE), exist_ok=True)
        with open(OUR_PA_FILE, "w") as f:
            f.write(pa)
    except Exception as e:
        log("не удалось сохранить адрес:", e)


def vol_enabled():
    """Мост управляет громкостью: задана громкость Алисы и ресивер это умеет."""
    return bool(VOLUME_DB) and CAL["volume_control"]


def receiver_on():
    if phys_addr().startswith("f"):
        log("CEC: нет физического адреса (HDMI не подключён / нет EDID), пропускаю")
        return
    if tv_is_on():
        # ТВ смотрят — не перехватываем ресивер (иначе ТВ забирает его обратно, звук скачет)
        log("CEC: ТВ включён — ресивер не трогаю")
        return
    if "pwr-state: on" in cec("--to", RECEIVER_LA, "--give-device-power-status"):
        # Ресивер уже включён. Не наша сессия — на нём слушают другой вход: не трогаем
        # (вход без CEC мы потом не заметим и выключим ресивер).
        if not state.get("session"):
            log("CEC: ресивер уже включён не Алисой — не перехватываю")
            return
        # Наша сессия: повторить переключение — ресивер мог пропустить его при загрузке
        # (вход/System Audio Mode не встали, звук уходит на ТВ). Не повторяем, если
        # громкость меняли руками — значит, ресивером пользуются.
        if not volume_touched():
            pa = state.get("path") or state.get("our_pa")
            if pa:
                ensure_audio_mode(pa)
        return
    log("CEC: включаю ресивер")
    if WAKE_TV:
        cec("--to", "0", "--image-view-on")
    # Пока ресивер загружается, он теряет команды — ждём, когда сообщит «on»,
    # и повторяем включение (сразу после standby он его может пропустить).
    known = state.get("our_pa")
    for i in range(max(1, int(CAL["power_wait_sec"] * 2))):
        if i % 10 == 0:
            power_on_cmd(CAL["power_on_method"], known, first=(i == 0))
        time.sleep(0.5)
        if "pwr-state: on" in cec("--to", RECEIVER_LA, "--give-device-power-status"):
            break
    else:
        log("CEC: ресивер не подтвердил включение")
    if known:
        # Адрес за ресивером постоянный — переключаем сразу, не дожидаясь перестройки
        # HDMI (иначе ресивер ~12 с играет последний вход, например ТВ).
        switch_to(known)
    pa = our_addr_behind_receiver()
    if pa is None:
        if not known:
            log("CEC: не получил адрес за ресивером, пропускаю")
            return
        pa = known
    if pa != known:
        remember_our_pa(pa)
    # Не Active Source: LG запоминает её даже в standby и потом включается на малине.
    # Set Stream Path переключает ресивер, а ТВ его игнорирует.
    log("CEC: переключаю ресивер на", pa)
    set_session(True)
    state["alice_vol"] = None
    state["path"] = pa
    state["we_are_source"] = True
    switch_to(pa)
    # Без System Audio Mode ресивер (Yamaha) отдаёт звук на ТВ, а не на свои колонки.
    if CAL["use_sam"]:
        cec("--to", RECEIVER_LA, "--system-audio-mode-request", "phys-addr=" + pa)
    # Громкость — сразу: через ~4 с после включения ресивер перестраивает HDMI
    # и ~12 с не отвечает по CEC; обычно успеваем до этого.
    if vol_enabled():
        vol = wait_volume()
        if vol is not None:
            if state.get("tv_volume") is None:
                remember_tv_volume(vol)   # ТВ ещё ни разу не видели включённым
            with tv_lock:   # ТВ мог уже забрать ресивер — тогда громкость Алисы не ставим
                if state.get("session"):
                    state["alice_vol"] = set_volume(db_to_cec(float(VOLUME_DB)))
    if state.get("session"):
        ensure_audio_mode(pa)


def ensure_audio_mode(pa):
    """Убедиться, что ресивер в System Audio Mode (иначе звук идёт на ТВ). Сразу после
    включения ресивер перестраивает HDMI и может пропустить переключение — повторяем."""
    if not CAL["use_sam"]:
        return   # ресивер без System Audio Mode — проверять нечего
    for i in range(10):
        if "sys-aud-status: on" in cec("--to", RECEIVER_LA, "--give-system-audio-mode-status"):
            if i:
                log("CEC: System Audio Mode включился с %d-й попытки" % (i + 1))
            return
        if not state.get("session"):
            return   # ТВ забрал ресивер или его выключили
        log("CEC: System Audio Mode выключен — повторяю переключение на", pa)
        switch_to(pa)
        cec("--to", RECEIVER_LA, "--system-audio-mode-request", "phys-addr=" + pa)
        time.sleep(3)
    log("CEC: System Audio Mode так и не включился")


def volume_touched():
    """Громкость ресивера ушла от выставленной Алисой — ею пользуются руками."""
    alice_vol = state.get("alice_vol")
    if alice_vol is None:
        return False
    vol, _ = audio_status()
    return vol is not None and abs(vol - alice_vol) > 1


SESSION_FILE = "/var/lib/alice-bridge/session"   # сессия Алисы идёт (переживает перезапуск)


def set_session(on):
    """Сессия Алисы = ресивер включила Алиса. Флаг на диске нужен, чтобы после
    перезапуска/перезагрузки малины не принять чужой включённый ресивер за свой."""
    state["session"] = on
    try:
        if on:
            os.makedirs(os.path.dirname(SESSION_FILE), exist_ok=True)
            open(SESSION_FILE, "w").close()
        elif os.path.exists(SESSION_FILE):
            os.remove(SESSION_FILE)
    except Exception as e:
        log("не удалось сохранить флаг сессии:", e)


# ---------------------------------------------------------------- громкость ТВ
TV_VOLUME_FILE = "/var/lib/alice-bridge/tv_volume"
OUR_PA_FILE = "/var/lib/alice-bridge/our_pa"   # наш физический адрес за ресивером


def load_tv_volume():
    try:
        with open(TV_VOLUME_FILE) as f:
            return int(f.read())
    except Exception:
        return None


def remember_tv_volume(vol):
    if vol == state.get("tv_volume"):
        return
    state["tv_volume"] = vol
    log("CEC: громкость ТВ", db_str(vol))
    try:
        os.makedirs(os.path.dirname(TV_VOLUME_FILE), exist_ok=True)
        with open(TV_VOLUME_FILE, "w") as f:
            f.write(str(vol))
    except Exception as e:
        log("не удалось сохранить громкость ТВ:", e)


def restore_tv_volume(reason):
    vol = state.get("tv_volume")
    if not vol_enabled() or vol is None or audio_status()[0] is None:
        return
    log("CEC: %s, возвращаю громкость ТВ %s" % (reason, db_str(vol)))
    set_volume(vol)


tv_lock = threading.Lock()


def tv_took_over(reason):
    """ТВ забрал ресивер во время сессии Алисы — вернуть громкость ТВ."""
    with tv_lock:
        if not state.get("session"):
            return
        set_session(False)
        state["we_are_source"] = False
        restore_tv_volume(reason)


tv_wake = threading.Event()


def tv_watch():
    """Раз в 10 с (при включённом ТВ — 3 с, или сразу по событию от ТВ) проверяет питание ТВ.
    ТВ включён и источник не мы -> запоминаем громкость ресивера как громкость ТВ.
    ТВ включился во время сессии Алисы -> отдаём ресивер ТВ с его громкостью."""
    tv_was_on = None
    while True:
        # пока ТВ включён — опрос чаще, чтобы поймать последнюю громкость перед выключением
        tv_wake.wait(3 if tv_was_on else 10)
        tv_wake.clear()
        if state.get("calibrating"):
            continue   # идёт автокалибровка — громкость и питание сейчас «не настоящие»
        tv_on = tv_is_on()
        if tv_on is None:
            continue
        state["tv_on"] = tv_on
        if tv_on and not tv_was_on:
            # узнать, что показывает ТВ: источник ответит ACTIVE_SOURCE, монитор обновит path
            state["path"] = None
            cec("--to", "15", "--request-active-source")
        if tv_on and tv_was_on is False and state.get("session"):
            tv_took_over("включился ТВ")
        elif state.get("session") or volume_lock.locked():
            pass   # сессия Алисы или идёт регулировка — громкость сейчас не «телевизорная»
        elif (tv_on and not state["we_are_source"] and state.get("path") is not None
              and state["path"] != phys_addr()):
            # ТВ включён и точно показывает не малину — громкость ресивера сейчас «телевизорная»
            vol, muted = audio_status()
            if vol is not None and not muted:
                remember_tv_volume(vol)
        tv_was_on = tv_on


def audio_status():
    out = cec("--to", RECEIVER_LA, "--give-audio-status")
    m = re.search(r"aud-vol-status:\s*(\d+)", out)
    muted = "aud-mute-status: on" in out
    if m:   # последнее известное значение — для веб-интерфейса
        state["rcv_vol"], state["rcv_muted"] = int(m.group(1)), muted
    return (int(m.group(1)) if m else None), muted


def press(key, n=1, hold=False):
    """n нажатий одним вызовом cec-ctl. hold=True: серия «нажато» без отпускания
    (зажатая кнопка) — Yamaha меняет громкость в ~4 раза быстрее."""
    msgs = []
    for _ in range(n):
        msgs += ["--user-control-pressed", "ui-cmd=" + key]
        if not hold:
            msgs.append("--user-control-released")
    if hold:
        msgs.append("--user-control-released")
    cec("--to", RECEIVER_LA, *msgs)


def db_to_cec(db):
    lo, hi = CAL["vol_min_db"], CAL["vol_max_db"]
    return max(0, min(100, round((db - lo) / (hi - lo) * 100)))


def db_str(vol):
    lo, hi = CAL["vol_min_db"], CAL["vol_max_db"]
    return "%d (≈%.0f дБ)" % (vol, lo + vol / 100 * (hi - lo))


def wait_volume():
    """Ресивер после включения на время перестройки HDMI не отвечает — ждём
    (volume_wait_sec, для RX-V371 до ~30 с)."""
    for _ in range(max(1, int(CAL["volume_wait_sec"] / 0.3))):
        vol, _ = audio_status()
        if vol is not None:
            return vol
        time.sleep(0.3)
    log("CEC: ресивер не сообщил громкость")
    return None


volume_lock = threading.Lock()


def set_volume(target):
    with volume_lock:
        return _set_volume(target)


def _set_volume(target, cal=None):
    """Довести громкость ресивера до target (шкала CEC 0-100) кнопками.
    Шаг кнопки и таблица «зажатой кнопки» — из калибровки (cal, по умолчанию CAL).
    Точность ±1 (при крупном шаге — полшага): часть значений недостижима.
    Если громкость пошла ПРОТИВ наших нажатий — её в это время крутят пультом или ручкой:
    прекращаем, иначе цикл борется с человеком до 40 итераций. Возвращаем target, чтобы
    вызывающий увидел расхождение с фактической громкостью (volume_touched)."""
    cal = cal or CAL
    unit = cal["vol_step"]
    tol = max(1, math.ceil(unit / 2))
    series = sorted(((units, n) for n, units in cal["hold_table"]), reverse=True)
    try_abs = cal["abs_volume"]
    before = step = None   # громкость перед нашим последним нажатием и его направление (+1/-1)
    for _ in range(40):
        vol, muted = audio_status()
        if vol is None:
            vol = wait_volume()
            if vol is None:
                return
            before = None
            continue
        if muted:
            press("mute")
            time.sleep(1)
            before = None
            continue
        if before is not None and (vol - before) * step < 0:
            log("CEC: громкость меняют вручную (%s) — регулировку прекращаю" % db_str(vol))
            return target
        diff = target - vol
        if abs(diff) <= tol:
            log("CEC: громкость ресивера", db_str(vol))
            return vol
        if try_abs:
            # CEC 2.0: громкость одним сообщением. Не сработало — дальше кнопками.
            try_abs = False
            cec("--to", RECEIVER_LA, "--set-audio-volume-level", "audio-volume-level=%d" % target)
            time.sleep(0.4)
            before = None
            continue
        key = "volume-up" if diff > 0 else "volume-down"
        before, step = vol, (1 if diff > 0 else -1)
        # Ресивер ускоряется при удержании: серия «нажато» ×N -> максимум единиц
        # (таблица из калибровки; RX-V371: 10->4, 15->9, 20->17, 25->32). Берём самую
        # длинную серию, которая не проскочит цель; остаток — одиночными нажатиями.
        d = abs(diff)
        for units, n in series:
            if d >= units + 1:
                press(key, n, hold=True)
                break
        else:
            press(key, max(1, min(40, round((d - 1) / unit))))
        time.sleep(0.15)
    log("CEC: не удалось выставить громкость")


def receiver_off():
    # Спросить шину, кто сейчас источник: если ответит ТВ или другое устройство,
    # монитор сбросит we_are_source и ресивер останется включённым.
    cec("--to", "15", "--request-active-source")
    time.sleep(2)
    session = state.get("session", False)
    set_session(False)
    if not session:
        log("CEC: сессии Алисы нет (ресивер включали не мы или его забрал ТВ) — standby не отправляю")
        return
    # Вход без CEC (аналог, тюнер) ресивер по шине не сообщает. Если громкость
    # поменяли руками — ресивером пользуются: не выключаем и громкость не трогаем.
    if volume_touched():
        log("CEC: громкость меняли вручную — ресивером пользуются, standby не отправляю")
        return
    restore_tv_volume("Алиса закончила")
    if not state["we_are_source"]:
        log("CEC: активный источник уже другой, standby не отправляю")
        return
    log("CEC: standby ресивера")
    cec("--to", RECEIVER_LA, "--standby")
    if WAKE_TV:
        cec("--to", "0", "--standby")
    state["we_are_source"] = False


def cec_monitor():
    """Следит за шиной: кто-то другой стал источником -> мы не выключаем ресивер."""
    while True:
        try:
            p = subprocess.Popen(["cec-ctl", "-d", CEC_DEV, "-M"],
                                 stdout=subprocess.PIPE, text=True)
            cur = ""   # заголовок текущего сообщения, к которому относятся строки параметров
            for line in p.stdout:
                if line.startswith("\t") and cur and ":" in line:
                    log("CEC <-    ", line.strip())   # параметры сообщения (адреса и т.п.)
                    m = re.match(r"\s*(?:new-)?phys-addr:\s*([0-9a-f.]+)", line)
                    if m and re.search(r"ROUTING_CHANGE|SET_STREAM_PATH|(?<!REQUEST_)ACTIVE_SOURCE \(", cur):
                        on_path(m.group(1), cur.startswith("Received from TV"))
                    continue
                cur = ""
                if not line.startswith("Received from"):
                    continue
                # ответы на наши же запросы и периодический Vendor ID от LG не интересны
                if re.search(r"DEVICE_VENDOR_ID|REPORT_POWER_STATUS|REPORT_AUDIO_STATUS", line):
                    continue
                log("CEC <-", line.strip())
                if not re.search(r"SET_SYSTEM_AUDIO_MODE|REPORT_PHYSICAL_ADDR", line):
                    cur = line
                from_tv = line.startswith("Received from TV")
                if from_tv:
                    # ТВ что-то делает (при включении сразу опрашивает устройства,
                    # а ACTIVE_SOURCE шлёт только секунд через 15) — проверить, не включился ли
                    tv_wake.set()
                if re.search(r"(?<!REQUEST_)ACTIVE_SOURCE \(|ROUTING_CHANGE|SET_STREAM_PATH|STANDBY", line):
                    state["we_are_source"] = False
                    if "STANDBY" in line:   # ресивер выключили — сессия Алисы закончена
                        set_session(False)
                        if from_tv and time.monotonic() - state.get("last_signal", 0) < 5:
                            # ТВ выключился и погасил ресивер, а Алиса играет — включаем обратно
                            bg(reclaim_receiver)
                # На REQUEST_ACTIVE_SOURCE не отвечаем: иначе ТВ переключится на пустой вход малины.
        except Exception as e:
            log("cec monitor error:", e)
        time.sleep(5)


def on_path(addr, from_tv):
    """Кто-то сменил текущий источник на addr (нужно, чтобы не записать громкость
    Алисы как громкость ТВ, когда ТВ показывает малину)."""
    state["path"] = addr
    if from_tv and addr != phys_addr() and state.get("session"):
        bg(lambda: tv_took_over("ТВ забрал ресивер"))


reclaim_lock = threading.Lock()


def reclaim_receiver():
    if not reclaim_lock.acquire(blocking=False):
        return   # уже включаем
    try:
        log("CEC: ТВ выключил ресивер, а Алиса играет — включаю обратно")
        # дождаться, пока ТВ сам уйдёт в standby, иначе receiver_on решит, что ТВ смотрят
        for _ in range(15):
            time.sleep(1)
            if tv_is_on() is False:
                break
        time.sleep(2)   # ресивер не сразу принимает команды после ухода в standby
        receiver_on()
    finally:
        reclaim_lock.release()


def watchdog():
    """Алиса играет, а ресивер выключен (погасили пультом, сбой CEC) — включить обратно."""
    while True:
        time.sleep(WATCHDOG_SEC or 5)
        if not WATCHDOG_SEC or state.get("calibrating"):
            continue          # проверка выключена (настройку можно поменять на ходу) / идёт калибровка
        if time.monotonic() - state.get("last_signal", 0) > 5:
            continue          # Алиса молчит — ресивер и должен быть выключен
        if reclaim_lock.locked() or volume_lock.locked():
            continue          # включение/регулировка уже идёт
        if "pwr-state: standby" not in cec("--to", RECEIVER_LA, "--give-device-power-status"):
            continue          # ресивер включён либо не ответил
        log("CEC: Алиса играет, а ресивер выключен — включаю")
        with reclaim_lock:
            receiver_on()     # внутри проверит, не смотрят ли ТВ


def bg(fn):
    threading.Thread(target=fn, daemon=True).start()


# ---------------------------------------------------------------- audio
def find_capture(root="/proc/asound"):
    """auto: звуковая карта с записью. Сначала плата HiFiBerry (DAC+ ADC и т.п. на
    гребёнке), потом USB-карта, потом любая другая карта, у которой есть запись."""
    if CAPTURE != "auto":
        return CAPTURE
    found = []
    for d in glob.glob(root + "/card[0-9]*"):
        pcms = sorted(glob.glob(d + "/pcm*c"))   # pcmNc = устройство N с записью
        m = re.search(r"card(\d+)$", d)
        if not pcms or not m:
            continue
        try:
            with open(d + "/id") as f:
                name = f.read().strip().lower()
        except OSError:
            name = ""
        rank = 0 if "hifiberry" in name else 1 if os.path.exists(d + "/usbid") else 2
        dev = re.search(r"pcm(\d+)c$", pcms[0]).group(1)
        found.append((rank, int(m.group(1)), "plughw:%s,%s" % (m.group(1), dev)))
    return min(found)[2] if found else None


def find_playback():
    if PLAYBACK != "auto":
        return PLAYBACK
    try:
        with open("/proc/asound/cards") as f:
            m = re.search(r"^\s*\d+\s+\[(\S*hdmi\S*)\s*\]", f.read(), re.M | re.I)
        if m:
            return "hdmi:CARD=%s,DEV=0" % m.group(1)
    except OSError:
        pass
    return "hdmi:CARD=vc4hdmi,DEV=0"


def fmt(dev):
    return ["-q", "-D", dev, "-f", "S16_LE", "-c", "2", "-r", str(RATE), "-t", "raw"]


class Player:
    def __init__(self):
        self.p = None
        self.retry_at = 0

    def write(self, data):
        now = time.monotonic()
        if self.p is None:
            if now < self.retry_at:
                return
            self.p = subprocess.Popen(["aplay", *fmt(find_playback()), "--buffer-time=200000"],
                                      stdin=subprocess.PIPE)
            log("HDMI: вывод запущен")
        try:
            self.p.stdin.write(data)
        except (BrokenPipeError, OSError):
            self.stop()
            self.retry_at = now + 5
            log("HDMI: вывод недоступен, повтор через 5 с")

    def stop(self):
        if self.p:
            try:
                self.p.kill()
                self.p.wait(2)
            except Exception:
                pass
        self.p = None


def peak_db(chunk):
    a = array.array("h", chunk)
    peak = max(max(a), -min(a), 1)
    return 20 * math.log10(peak / 32768)


def run():
    player = Player()
    # После перезапуска: ресивер включён, ТВ нет и сессия Алисы была не закрыта —
    # значит ресивер включила Алиса; запускаем таймер тишины, иначе он так и останется
    # включённым. Без флага сессии ресивер включили руками — его не трогаем.
    adopt = (os.path.exists(SESSION_FILE)
             and "pwr-state: on" in cec("--to", RECEIVER_LA, "--give-device-power-status")
             and tv_is_on() is False)
    if adopt:
        log("ресивер включён, ТВ выключен, сессия Алисы не закрыта — продолжаю её")
        state["session"] = state["we_are_source"] = True
    else:
        set_session(False)
    active = adopt
    above_since = None
    last_signal = time.monotonic() if adopt else 0.0
    last_log = 0.0
    while True:
        dev = find_capture()
        if not dev:
            log("нет звуковой карты с записью (HiFiBerry / USB), жду...")
            time.sleep(5)
            continue
        log("захват с", dev)
        state["capture"] = dev
        rec =subprocess.Popen(["arecord", *fmt(dev), "--buffer-time=100000"],
                               stdout=subprocess.PIPE)
        try:
            while True:
                chunk = rec.stdout.read(CHUNK_BYTES)
                if len(chunk) < CHUNK_BYTES:
                    break
                if HDMI_AUDIO:
                    player.write(chunk)
                elif player.p:
                    player.stop()   # передачу выключили в настройках на ходу
                    log("HDMI: вывод звука выключен")
                now = time.monotonic()
                db = peak_db(chunk)
                # во время автокалибровки сигнал не включает ресивер: им занята калибровка
                if db >= ON_DB and not state.get("calibrating"):
                    if above_since is None:
                        above_since = now
                    if now - above_since >= ON_SEC:
                        if now - last_signal >= REARM_SEC or not active:
                            log("сигнал %.1f dBFS -> включение" % db)
                            active = True
                            bg(receiver_on)
                        last_signal = now
                        state["last_signal"] = now
                else:
                    above_since = None
                    if active and now - last_signal >= OFF_SEC:
                        log("тишина %d с -> выключение" % OFF_SEC)
                        active = False
                        if STANDBY:
                            bg(receiver_off)
                # для веб-интерфейса: уровень, идёт ли отсчёт тишины и от какого момента
                state["level"], state["active"], state["sig_t"] = db, active, last_signal
                if DEBUG and now - last_log > 1:
                    log("уровень %.1f dBFS" % db)
                    last_log = now
        finally:
            rec.kill()
            rec.wait()
        log("захват прервался, перезапуск")
        time.sleep(2)


# ---------------------------------------------------------------- веб-интерфейс
START_TIME = time.time()

# Настройки, которые меняются из веба на ходу: ключ -> (тип, мин, макс).
# Остальные (устройства, адреса CEC, шкала громкости) — только через файл и перезапуск.
SETTINGS = {
    "VOLUME_DB": ("optfloat",),      # границы: VOL_MIN_DB .. WEB_VOL_LIMIT_DB
    "OFF_SEC": ("float", 10, 86400),
    "STANDBY": ("bool",),
    "ON_DB": ("float", -80, 0),
    "ON_SEC": ("float", 0.05, 10),
    "REARM_SEC": ("float", 1, 600),
    "WATCHDOG_SEC": ("float", 0, 3600),
    "WAKE_TV": ("bool",),
    "HDMI_AUDIO": ("bool",),
    "DEBUG": ("bool",),
}


def vol_limits():
    return CAL["vol_min_db"], min(CAL["vol_max_db"], WEB_VOL_LIMIT_DB)


def current_settings():
    g = globals()
    s = {k: g[k] for k in SETTINGS}
    try:
        s["VOLUME_DB"] = float(VOLUME_DB) if VOLUME_DB else None
    except ValueError:
        s["VOLUME_DB"] = None
    return s


def parse_settings(data):
    """Проверить присланные значения. ValueError с понятным текстом, если что-то не так."""
    new = {}
    for key, spec in SETTINGS.items():
        if key not in data:
            continue
        v = data[key]
        if spec[0] == "bool":
            if not isinstance(v, bool):
                raise ValueError("%s: нужно true или false" % key)
            new[key] = v
            continue
        if spec[0] == "optfloat" and v in ("", None):
            new[key] = ""
            continue
        if isinstance(v, bool):
            raise ValueError("%s: нужно число" % key)
        try:
            v = float(v)
        except (TypeError, ValueError):
            raise ValueError("%s: нужно число" % key)
        if not math.isfinite(v):
            raise ValueError("%s: нужно число" % key)
        lo, hi = vol_limits() if key == "VOLUME_DB" else spec[1:]
        if not lo <= v <= hi:
            raise ValueError("%s: допустимо от %g до %g" % (key, lo, hi))
        if key == "WATCHDOG_SEC" and 0 < v < 2:
            raise ValueError("WATCHDOG_SEC: 0 (не проверять) или от 2 с")
        new[key] = "%g" % v if key == "VOLUME_DB" else v
    return new


def env_value(v):
    if isinstance(v, bool):
        return "1" if v else "0"
    return "%g" % v if isinstance(v, float) else str(v)


def save_config(changed):
    """Записать изменённые ключи в файл настроек, не трогая остальные строки и комментарии."""
    try:
        with open(CONFIG_FILE, encoding="utf-8") as f:
            lines = f.read().splitlines()
    except FileNotFoundError:
        lines = []
    seen = set()
    for i, line in enumerate(lines):
        m = re.match(r"\s*([A-Z_]+)=", line)
        if m and m.group(1) in changed:
            lines[i] = "%s=%s" % (m.group(1), env_value(changed[m.group(1)]))
            seen.add(m.group(1))
    lines += ["%s=%s" % (k, env_value(v)) for k, v in changed.items() if k not in seen]
    tmp = CONFIG_FILE + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")
    os.chmod(tmp, 0o644)
    os.replace(tmp, CONFIG_FILE)


settings_lock = threading.Lock()


def apply_settings(new):
    """Сохранить в файл и применить на ходу. Возвращает список изменённых ключей."""
    with settings_lock:
        g = globals()
        changed = {k: v for k, v in new.items() if g[k] != v}
        if not changed:
            return []
        save_config(changed)   # не записалось — не применяем: после перезапуска было бы иначе
        g.update(changed)
        log("веб: настройки изменены:",
            ", ".join("%s=%s" % (k, env_value(v)) for k, v in changed.items()))
    if changed.get("VOLUME_DB") and state.get("session"):
        bg(apply_alice_volume)   # Алиса сейчас играет — новую громкость слышно сразу
    return sorted(changed)


def apply_alice_volume():
    with tv_lock:
        if state.get("session") and VOLUME_DB:
            state["alice_vol"] = set_volume(db_to_cec(float(VOLUME_DB)))


# ---------------------------------------------------------------- устройства и автокалибровка
def device_info(la):
    """Что отвечает устройство с логическим адресом la: производитель, имя, питание."""
    vendor = cec_field(cec("--to", la, "--give-device-vendor-id"), "vendor-id")
    power = cec_field(cec("--to", la, "--give-device-power-status"), "pwr-state")
    name = cec_field(cec("--to", la, "--give-osd-name"), "name")
    if vendor:   # «0x00a0de (Yamaha)» -> «Yamaha»
        m = re.search(r"\((.+)\)", vendor)
        vendor = m.group(1) if m else vendor
    return {"present": bool(vendor or power or name), "vendor": vendor, "name": name,
            "power": power.split(" ")[0] if power else None}


def detect_devices():
    d = {"receiver": device_info(RECEIVER_LA), "tv": device_info("0"),
         "our_pa": phys_addr(), "time": int(time.time())}
    state["devices"] = d
    return d


calib = {"running": False, "lines": [], "ok": None, "time": None}
cal_lock = threading.Lock()
POWER_LABELS = {"power-on-function": "кнопка «включить»", "sam": "запрос System Audio Mode",
                "power": "кнопка питания (переключатель)"}


class CalError(Exception):
    pass


def cal_log(msg):
    calib["lines"].append(time.strftime("%H:%M:%S ") + msg)
    log("калибровка:", msg)


def calibrate():
    """Автокалибровка под подключённые ресивер и ТВ. Условия: ТВ выключен, ресивер в
    standby, Алиса молчит. Включает ресивер, меряет, возвращает громкость и выключает."""
    if not cal_lock.acquire(blocking=False):
        return
    calib.update(running=True, lines=[], ok=None)
    state["calibrating"] = True
    new = json.loads(json.dumps(CAL))   # копия: в CAL попадёт только при успехе
    settings = {}
    try:
        _calibrate(new, settings)
        new["calibrated_at"] = int(time.time())
        CAL.update(new)
        save_cal()
        state["cal_loaded"] = True
        if settings:
            apply_settings(settings)
        calib["ok"] = True
        cal_log("готово: параметры сохранены")
    except CalError as e:
        calib["ok"] = False
        cal_log("не выполнена: %s" % e)
    except Exception as e:
        calib["ok"] = False
        cal_log("ошибка: %r" % (e,))
    finally:
        state["calibrating"] = False
        calib.update(running=False, time=int(time.time()))
        cal_lock.release()


def _calibrate(new, settings):
    cal_log("опрашиваю устройства")
    if phys_addr().startswith("f"):
        raise CalError("нет HDMI-подключения: малина не получила физический адрес")
    dev = detect_devices()
    rcv, tv = dev["receiver"], dev["tv"]
    if not rcv["present"]:
        raise CalError("ресивер не отвечает по CEC — включите на нём управление по HDMI (HDMI Control / CEC)")
    cal_log("ресивер: %s %s, питание: %s"
            % (rcv["vendor"] or "?", rcv["name"] or "", rcv["power"] or "нет ответа"))
    cal_log("ТВ: " + ("%s, питание: %s" % (tv["vendor"] or "?", tv["power"] or "нет ответа")
                      if tv["present"] else "не отвечает"))
    if tv["power"] in ("on", "to-on"):
        raise CalError("телевизор включён — выключите его и запустите калибровку снова")
    if state.get("session") or time.monotonic() - state.get("last_signal", 0) < 5:
        raise CalError("Алиса играет — дождитесь тишины и выключения ресивера")
    if rcv["power"] != "standby":
        raise CalError("ресивер включён — выключите его и запустите калибровку снова")
    new["receiver_vendor"] = rcv["vendor"] or ""
    new["receiver_name"] = rcv["name"] or ""
    new["tv_vendor"] = tv["vendor"] or ""
    new["tv_power_reply"] = tv["power"] is not None
    if not new["tv_power_reply"]:
        cal_log("ТВ в выключенном состоянии не отвечает — молчание буду считать «выключен»")

    # --- фон на линейном входе -> порог сигнала
    if "level" in state:
        cal_log("измеряю фон на линейном входе, 10 с")
        peak, end = -96.0, time.monotonic() + 10
        while time.monotonic() < end:
            peak = max(peak, state["level"])
            time.sleep(0.05)
        if peak > -30:
            cal_log("на входе %.0f dBFS — похоже, идёт звук; порог сигнала не меняю" % peak)
        else:
            thr = float(min(-25, max(-60, round(peak + 20))))
            settings["ON_DB"] = thr
            cal_log("фон %.0f dBFS -> порог сигнала %.0f dBFS" % (peak, thr))
    else:
        cal_log("звук с линейного входа не захватывается — порог сигнала не меняю")

    powered, v0 = False, None
    try:
        # --- чем включается ресивер
        known = state.get("our_pa")
        method = tried = None
        t_on = 0.0
        for m in POWER_METHODS:
            if tried and rcv_power() in ("on", "to-on"):
                method = tried          # предыдущий способ сработал, но с опозданием
                t_on = 15.0
                rcv_wait("on", 15)
                break
            cal_log("включаю ресивер: %s" % POWER_LABELS[m])
            t0 = time.monotonic()
            powered, tried = True, m
            power_on_cmd(m, known)
            if rcv_wait("on", 15):
                method, t_on = m, time.monotonic() - t0
                break
        if not method:
            raise CalError("ресивер не включился ни одним из способов")
        new["power_on_method"] = method
        new["power_wait_sec"] = float(max(10, min(120, round(t_on * 2 + 5))))
        cal_log("ресивер включился за %.1f с (%s)" % (t_on, POWER_LABELS[method]))
        t_boot = time.monotonic()

        # --- адрес малины за ресивером, переключение, System Audio Mode
        our = our_addr_behind_receiver() or known
        if not our:
            raise CalError("не определился адрес малины за ресивером — "
                           "малина должна быть подключена к HDMI-входу ресивера")
        remember_our_pa(our)
        cal_log("адрес малины за ресивером: %s" % our)
        switch_to(our)
        sam = False
        for _ in range(10):
            cec("--to", RECEIVER_LA, "--system-audio-mode-request", "phys-addr=" + our)
            if "sys-aud-status: on" in cec("--to", RECEIVER_LA, "--give-system-audio-mode-status"):
                sam = True
                break
            time.sleep(3)
        new["use_sam"] = sam
        cal_log("System Audio Mode: " + ("включается" if sam else "не включился — запрашивать не буду"))

        # --- громкость
        end = time.monotonic() + 60
        while v0 is None and time.monotonic() < end:
            v0 = audio_status()[0]
            if v0 is None:
                time.sleep(0.5)
        if v0 is None:
            new["volume_control"] = False
            cal_log("ресивер не сообщает громкость — мост не будет её менять")
        else:
            new["volume_wait_sec"] = float(max(20, min(90, round((time.monotonic() - t_boot) * 1.5 + 10))))
            calibrate_volume(new, v0)
    finally:
        if powered:
            try:
                if v0 is not None and new.get("volume_control"):
                    cal_log("возвращаю громкость %s" % db_str(v0))
                    _set_volume(v0, new)
                if tv_is_on():
                    cal_log("включился телевизор — ресивер оставляю включённым")
                else:
                    cec("--to", RECEIVER_LA, "--standby")
                    cal_log("ресивер выключен")
            except Exception as e:
                cal_log("не удалось вернуть ресивер в исходное состояние: %r" % (e,))


def rcv_wait(want, sec):
    end = time.monotonic() + sec
    while time.monotonic() < end:
        if rcv_power() == want:
            return True
        time.sleep(0.5)
    return False


def cal_measure(key, n, hold):
    """Нажать key n раз (hold — серией без отпускания); вернуть громкость до и после."""
    a = audio_status()[0]
    press(key, n, hold)
    time.sleep(0.5)
    b = audio_status()[0]
    if a is None or b is None:
        raise CalError("ресивер перестал сообщать громкость")
    return a, b


def calibrate_volume(new, v0):
    """Шаг кнопки и таблица «зажатой кнопки». Громкость уходит вниз от исходной и
    возвращается; выше исходной не поднимается дольше, чем на одну серию."""
    cal_log("громкость сейчас %s; меряю шаг кнопок (громкость на время уменьшится)" % db_str(v0))
    new["volume_control"] = True
    table = []
    new["hold_table"] = table

    # громкость одним сообщением (CEC 2.0)
    new["abs_volume"] = False
    if v0 >= 4:
        out = cec("--to", RECEIVER_LA, "--set-audio-volume-level", "audio-volume-level=%d" % (v0 - 3))
        time.sleep(0.7)
        v = audio_status()[0]
        if v is not None and abs(v - (v0 - 3)) <= 1 and "Feature Abort" not in out:
            new["abs_volume"] = True
            cec("--to", RECEIVER_LA, "--set-audio-volume-level", "audio-volume-level=%d" % v0)
            time.sleep(0.7)
    cal_log("установка громкости одним сообщением (CEC 2.0): "
            + ("поддерживается" if new["abs_volume"] else "нет, только кнопками"))

    # одиночные нажатия
    a, b = cal_measure("volume-down", 10, False)
    delta = a - b
    if delta <= 0 and a <= 5:   # упёрлись в ноль — меряем вверх
        a, b = cal_measure("volume-up", 10, False)
        delta = b - a
    if delta <= 0:
        if not new["abs_volume"]:
            new["volume_control"] = False
            cal_log("кнопки громкости по CEC не действуют — мост не будет менять громкость")
        else:
            cal_log("кнопки громкости по CEC не действуют — громкость только одним сообщением")
        return
    new["vol_step"] = round(delta / 10, 2)
    cal_log("одно нажатие: %.2f ед. шкалы" % new["vol_step"])

    # серии «зажатой кнопки»
    for n in (10, 15, 20, 25):
        if tv_is_on():
            raise CalError("включился телевизор")
        a, b = cal_measure("volume-down", n, True)
        c, d = cal_measure("volume-up", n, True)
        down = a - b if b > 0 else 0       # упёрлись в край шкалы — замер не годится
        up = d - c if d < 100 else 0
        units = max(down, up)
        cal_log("серия из %d удержаний: %d ед." % (n, units))
        if units >= 2 and (not table or units > table[-1][1]):
            table.append([n, float(units)])
        if d > v0:
            _set_volume(v0, new)
    if not table:
        cal_log("удержание кнопки не ускоряет — буду менять одиночными нажатиями")


def autostart():
    """После запуска: опросить устройства; при первом запуске (нет файла калибровки)
    или смене ресивера — автокалибровка, как только позволят условия."""
    time.sleep(15)
    while True:
        d = detect_devices()
        rcv = d["receiver"]
        log("устройства: ресивер %s, ТВ %s, адрес малины %s"
            % ((rcv["vendor"] or "") + " " + (rcv["name"] or "") if rcv["present"] else "не отвечает",
               d["tv"]["vendor"] or ("не отвечает" if not d["tv"]["present"] else "?"), d["our_pa"]))
        changed = (rcv["vendor"] and CAL["receiver_vendor"] and rcv["vendor"] != CAL["receiver_vendor"])
        if not AUTO_CALIBRATE or (state.get("cal_loaded") and not changed):
            return
        log("калибровка: %s — запускаю автокалибровку"
            % ("другой ресивер" if changed else "первый запуск"))
        calibrate()
        if calib["ok"]:
            return
        time.sleep(300)   # условия не подошли (ТВ включён, Алиса играет...) — попробуем позже


live_lock = threading.Lock()


def refresh_live():
    """Опросить ресивер по CEC для страницы состояния (питание, громкость) и питание малины."""
    if volume_lock.locked() or reclaim_lock.locked():
        return   # идёт включение/регулировка — не занимаем шину
    if not live_lock.acquire(blocking=False):
        return
    try:
        m = re.search(r"pwr-state:\s*([\w-]+)",
                      cec("--to", RECEIVER_LA, "--give-device-power-status"))
        state["rcv_power"] = m.group(1) if m else None
        if m and m.group(1) == "on":
            audio_status()
        try:
            r = subprocess.run(["vcgencmd", "get_throttled"],
                               capture_output=True, text=True, timeout=5)
            state["throttled"] = int(r.stdout.strip().split("=")[1], 16)
        except Exception:
            state["throttled"] = None
    finally:
        live_lock.release()


def vol_db(vol):
    lo, hi = CAL["vol_min_db"], CAL["vol_max_db"]
    return None if vol is None else round(lo + vol / 100 * (hi - lo), 1)


def cal_view():
    """Калибровка для веб-страницы: таблица удержаний — строкой «10:4, 15:9»."""
    c = dict(CAL)
    c["hold_table"] = ", ".join("%d:%g" % (n, u) for n, u in CAL["hold_table"])
    return c


def post_settings(data):
    changed = apply_settings(parse_settings(data))
    return {"changed": changed, "settings": current_settings()}


def post_calibration(data):
    """Ручная правка параметров калибровки."""
    if calib["running"]:
        raise ValueError("идёт автокалибровка — дождитесь её окончания")
    new = check_cal(data)
    with settings_lock:
        changed = sorted(k for k, v in new.items() if CAL[k] != v)
        if changed:
            old = {k: CAL[k] for k in changed}
            CAL.update(new)
            try:
                save_cal()
            except OSError:
                CAL.update(old)
                raise
            state["cal_loaded"] = True
            log("веб: калибровка изменена вручную:", ", ".join(changed))
    return {"changed": changed, "cal": cal_view()}


def post_calibrate(data):
    if calib["running"]:
        raise ValueError("автокалибровка уже идёт")
    bg(calibrate)
    return {"started": True}


def post_remember_volume(data):
    """Взять текущую громкость ресивера как громкость Алисы — без цифр и шкал."""
    if not CAL["volume_control"]:
        raise ValueError("ресивер не управляется по громкости (см. калибровку)")
    if rcv_power() != "on":
        raise ValueError("ресивер выключен — включите его и выставьте нужную громкость")
    vol = audio_status()[0]
    if vol is None:
        raise ValueError("ресивер не сообщил громкость")
    db = vol_db(vol)
    lo, hi = vol_limits()
    if db > hi:
        raise ValueError("сейчас %g дБ — это выше разрешённого предела %g дБ" % (db, hi))
    changed = apply_settings({"VOLUME_DB": "%g" % db})
    return {"changed": changed, "settings": current_settings(), "volume_db": db}


POST_ROUTES = {
    "/api/settings": post_settings,
    "/api/calibration": post_calibration,
    "/api/calibrate": post_calibrate,
    "/api/volume/remember": post_remember_volume,
}


def memory_info():
    """ОЗУ (всего/доступно) и диск с корневым разделом (всего/свободно), в байтах."""
    info = {"ram_total": None, "ram_avail": None, "disk_total": None, "disk_free": None}
    try:
        with open("/proc/meminfo") as f:
            mem = dict(re.findall(r"^(\w+):\s+(\d+) kB", f.read(), re.M))
        info["ram_total"] = int(mem["MemTotal"]) * 1024
        info["ram_avail"] = int(mem["MemAvailable"]) * 1024
    except Exception:
        pass
    try:
        d = shutil.disk_usage("/")
        info["disk_total"], info["disk_free"] = d.total, d.free
    except Exception:
        pass
    return info


def status():
    now = time.monotonic()
    active = state.get("active", False)
    try:
        with open("/sys/class/thermal/thermal_zone0/temp") as f:
            temp = round(int(f.read()) / 1000, 1)
    except Exception:
        temp = None
    lo, hi = vol_limits()
    return {
        "host": socket.gethostname(),
        "level": round(state.get("level", -96.0), 1),
        "playing": now - state.get("last_signal", 0) < 2,
        "active": active,
        "off_in": max(0, round(OFF_SEC - (now - state.get("sig_t", now)))) if active else None,
        "session": bool(state.get("session")),
        "tv_on": state.get("tv_on"),
        "rcv_power": state.get("rcv_power"),
        "rcv_vol_db": vol_db(state.get("rcv_vol")),
        "rcv_muted": bool(state.get("rcv_muted")),
        "tv_vol_db": vol_db(state.get("tv_volume")),
        "temp": temp,
        "throttled": state.get("throttled"),
        "mem": memory_info(),
        "uptime": int(time.time() - START_TIME),
        "settings": current_settings(),
        "limits": {"vol_min": lo, "vol_max": hi},
        "hw": {
            "CAPTURE": state.get("capture") or CAPTURE, "PLAYBACK": find_playback(), "RATE": RATE,
            "CEC_DEV": CEC_DEV, "RECEIVER_LA": RECEIVER_LA, "OSD_NAME": OSD_NAME,
            "our_pa": state.get("our_pa"), "CONFIG_FILE": CONFIG_FILE, "CAL_FILE": CAL_FILE,
        },
        "cal": cal_view(),
        "calib": calib,
        "devices": state.get("devices"),
        "log": list(log_buf)[-150:],
    }


class Web(http.server.BaseHTTPRequestHandler):
    timeout = 15   # зависший клиент не держит поток вечно

    def log_message(self, *a):
        pass

    def reply(self, code, body, ctype="application/json; charset=utf-8"):
        if not isinstance(body, bytes):
            body = json.dumps(body, ensure_ascii=False).encode()
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(body)

    def do_GET(self):
        path, _, query = self.path.partition("?")
        if path == "/":
            self.reply(200, PAGE.encode(), "text/html; charset=utf-8")
        elif path == "/api/status":
            if "live=1" in query:
                refresh_live()
            self.reply(200, status())
        else:
            self.reply(404, {"error": "нет такой страницы"})

    def do_POST(self):
        handler = POST_ROUTES.get(self.path)
        if not handler:
            return self.reply(404, {"error": "нет такой страницы"})
        # только JSON: обычная форма с чужого сайта так настройки не поменяет
        if "json" not in self.headers.get("Content-Type", ""):
            return self.reply(415, {"error": "нужен application/json"})
        try:
            n = int(self.headers.get("Content-Length", "0"))
            if not 0 < n <= 10000:
                raise ValueError("неверный размер запроса")
            data = json.loads(self.rfile.read(n))
            if not isinstance(data, dict):
                raise ValueError("нужен объект с настройками")
            result = handler(data)
        except ValueError as e:
            return self.reply(400, {"error": str(e)})
        except OSError as e:
            return self.reply(500, {"error": "не удалось записать настройки: %s" % e})
        self.reply(200, result)


def web_server():
    while True:
        try:
            srv = http.server.ThreadingHTTPServer(("", WEB_PORT), Web)
            srv.daemon_threads = True
            log("веб-интерфейс: порт", WEB_PORT)
            srv.serve_forever()
        except Exception as e:
            log("веб-интерфейс недоступен:", e)
        time.sleep(30)


PAGE = r"""<!doctype html>
<html lang="ru">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Мост Алисы</title>
<style>
:root { --bg:#f3f4f6; --card:#fff; --fg:#16181d; --mut:#667085; --line:#e2e5ea; --acc:#2563eb;
        --ok:#15803d; --warn:#b45309; --bad:#b91c1c; --track:#e5e7eb; }
@media (prefers-color-scheme: dark) {
  :root { --bg:#111317; --card:#1b1e24; --fg:#e7e9ee; --mut:#98a2b3; --line:#2c313a; --acc:#6ea0ff;
          --ok:#4ade80; --warn:#fbbf24; --bad:#f87171; --track:#2c313a; }
}
* { box-sizing:border-box; }
body { margin:0; background:var(--bg); color:var(--fg);
       font:15px/1.45 system-ui,-apple-system,"Segoe UI",Roboto,sans-serif; }
main { max-width:720px; margin:0 auto; padding:16px; }
h1 { font-size:20px; margin:4px 0 2px; }
.sub { color:var(--mut); font-size:13px; margin-bottom:14px; }
section, details { background:var(--card); border:1px solid var(--line); border-radius:10px;
                   padding:14px 16px; margin-bottom:12px; }
h2, summary { font-size:13px; font-weight:600; text-transform:uppercase; letter-spacing:.05em;
              color:var(--mut); margin:0 0 10px; }
summary { cursor:pointer; margin:0; }
details[open] summary { margin-bottom:10px; }
.row { display:flex; justify-content:space-between; gap:12px; padding:5px 0;
       border-top:1px solid var(--line); }
.row:first-of-type { border-top:0; }
.row > span:first-child { color:var(--mut); }
.row > span:last-child { text-align:right; font-variant-numeric:tabular-nums; }
.ok { color:var(--ok); } .warn { color:var(--warn); } .bad { color:var(--bad); }
.meter { position:relative; height:10px; background:var(--track); border-radius:5px;
         margin:8px 0 4px; overflow:hidden; }
.meter i { position:absolute; left:0; top:0; bottom:0; background:var(--acc); width:0;
           transition:width .15s linear; }
.meter b { position:absolute; top:0; bottom:0; width:2px; background:var(--bad); }
.scale { display:flex; justify-content:space-between; color:var(--mut); font-size:12px; }
label.f { display:block; padding:9px 0; border-top:1px solid var(--line); }
label.f:first-of-type { border-top:0; }
label.f .t { display:flex; justify-content:space-between; align-items:center; gap:12px; }
label.f small { display:block; color:var(--mut); font-size:12.5px; margin-top:3px; }
input[type=number] { width:104px; padding:6px 8px; font:inherit; color:inherit; text-align:right;
                     background:var(--bg); border:1px solid var(--line); border-radius:6px; }
input[type=text], select { width:210px; max-width:55vw; padding:6px 8px; font:inherit; color:inherit;
                           background:var(--bg); border:1px solid var(--line); border-radius:6px; }
input[type=checkbox] { width:20px; height:20px; accent-color:var(--acc); flex:none; }
button.sm { padding:4px 10px; font-size:12.5px; margin-top:6px; }
h3 { font-size:13px; color:var(--mut); margin:14px 0 0; padding-top:10px;
     border-top:1px solid var(--line); font-weight:600; }
.bar { display:flex; align-items:center; gap:12px; margin-top:12px; flex-wrap:wrap; }
button { font:inherit; padding:8px 18px; border-radius:7px; border:1px solid var(--acc);
         background:var(--acc); color:#fff; cursor:pointer; }
button.sec { background:transparent; color:var(--acc); }
button:disabled { opacity:.5; cursor:default; }
#msg { font-size:13.5px; }
pre { margin:0; max-height:340px; overflow:auto; font:12px/1.4 ui-monospace,Consolas,monospace;
      white-space:pre-wrap; word-break:break-word; }
</style>
</head>
<body>
<main>
<h1>Мост Алисы</h1>
<div class="sub" id="sub">загрузка…</div>

<section>
  <h2>Состояние</h2>
  <div class="row"><span>Алиса</span><span id="alice">—</span></div>
  <div class="meter"><i id="lvl"></i><b id="thr"></b></div>
  <div class="scale"><span>−80</span><span id="lvltxt">— dBFS</span><span>0</span></div>
  <div class="row" style="margin-top:8px"><span>Ресивер</span><span id="rcv">—</span></div>
  <div class="row"><span>Громкость ресивера</span><span id="rvol">—</span></div>
  <div class="row"><span>Телевизор</span><span id="tv">—</span></div>
  <div class="row"><span>Запомненная громкость ТВ</span><span id="tvvol">—</span></div>
  <div class="row"><span>Ресивером управляет мост</span><span id="sess">—</span></div>
  <div class="row"><span>Малина</span><span id="pi">—</span></div>
  <div class="row"><span>Оперативная память</span><span id="ram">—</span></div>
  <div class="row"><span>Постоянная память (SD-карта)</span><span id="disk">—</span></div>
</section>

<section>
  <h2>Настройки</h2>
  <form id="form">
    <label class="f"><span class="t"><span>Громкость ресивера для Алисы, дБ</span>
      <input type="number" id="VOLUME_DB" step="0.5"></span>
      <small>Как на дисплее ресивера. Выставляется при включении Алисой; если Алиса сейчас играет —
      сразу. Пусто — громкость не трогать. <span id="vlim"></span><br>
      <button type="button" class="sec sm" id="remember">Взять текущую громкость ресивера</button>
      <span id="rmsg"></span></small></label>
    <label class="f"><span class="t"><span>Выключать ресивер после тишины</span>
      <input type="checkbox" id="STANDBY"></span>
      <small>Только если ресивер включила Алиса и им не пользуются.</small></label>
    <label class="f"><span class="t"><span>Тишина до выключения, с</span>
      <input type="number" id="OFF_SEC" step="1" min="10" max="86400"></span></label>

    <h3>Определение сигнала</h3>
    <label class="f"><span class="t"><span>Порог сигнала, dBFS</span>
      <input type="number" id="ON_DB" step="1" min="-80" max="0"></span>
      <small>Пик на line-in, выше которого считается, что Алиса играет (красная метка на шкале).
      Фон Алисы в ожидании около −62.</small></label>
    <label class="f"><span class="t"><span>Сигнал держится до включения, с</span>
      <input type="number" id="ON_SEC" step="0.05" min="0.05" max="10"></span></label>
    <label class="f"><span class="t"><span>Пауза до повторного включения, с</span>
      <input type="number" id="REARM_SEC" step="1" min="1" max="600"></span>
      <small>После такой паузы новый сигнал снова включает и переключает ресивер.</small></label>

    <h3>Дополнительно</h3>
    <label class="f"><span class="t"><span>Проверка «ресивер включён», с</span>
      <input type="number" id="WATCHDOG_SEC" step="1" min="0" max="3600"></span>
      <small>Пока Алиса играет: если ресивер оказался выключен — включить. 0 — не проверять.</small></label>
    <label class="f"><span class="t"><span>Передавать звук на ресивер по HDMI</span>
      <input type="checkbox" id="HDMI_AUDIO"></span>
      <small>Включено: звук с линейного входа малины идёт на ресивер по HDMI. Выключить, если Алиса
      подключена к аналоговому входу ресивера, привязанному к HDMI-входу малины: тогда малина только
      следит за сигналом и управляет ресивером.</small></label>
    <label class="f"><span class="t"><span>Включать и выключать телевизор</span>
      <input type="checkbox" id="WAKE_TV"></span></label>
    <label class="f"><span class="t"><span>Уровень сигнала в журнал</span>
      <input type="checkbox" id="DEBUG"></span>
      <small>Раз в секунду, для подбора порога. Не оставлять включённым.</small></label>

    <div class="bar">
      <button type="submit" id="save">Сохранить</button>
      <button type="button" class="sec" id="reset">Отменить правки</button>
      <span id="msg"></span>
    </div>
  </form>
</section>

<section>
  <h2>Калибровка под ресивер и телевизор</h2>
  <div class="row"><span>Ресивер</span><span id="drcv">—</span></div>
  <div class="row"><span>Телевизор</span><span id="dtv">—</span></div>
  <div class="row"><span>Последняя автокалибровка</span><span id="cwhen">—</span></div>
  <div class="bar">
    <button type="button" id="calib">Запустить автокалибровку</button>
    <span id="cmsg"></span>
  </div>
  <div class="sub" style="margin:8px 0 0">Перед запуском: телевизор выключен, ресивер выключен, Алиса
    молчит. Мост включит ресивер, на 1–2 минуты займёт его, уменьшит и вернёт громкость, затем выключит.
    Параметры ниже будут перезаписаны измеренными, порог сигнала — подобран по фону.</div>
  <pre id="calog" style="margin-top:10px; display:none"></pre>

  <form id="cform">
    <h3>Включение и переключение</h3>
    <label class="f"><span class="t"><span>Чем включать ресивер</span>
      <select id="power_on_method">
        <option value="power-on-function">кнопка «включить»</option>
        <option value="sam">запрос System Audio Mode</option>
        <option value="power">кнопка питания (переключатель)</option>
      </select></span></label>
    <label class="f"><span class="t"><span>Ждать включения ресивера, с</span>
      <input type="number" id="power_wait_sec" step="1" min="3" max="120"></span></label>
    <label class="f"><span class="t"><span>Чем переключать вход на малину</span>
      <select id="switch_method">
        <option value="stream-path">Set Stream Path</option>
        <option value="active-source">Active Source</option>
      </select></span>
      <small>Автоматически не определяется: по CEC не узнать, какой вход выбран. Set Stream Path не
      заставляет ТВ потом включаться на малине; Active Source — если ресивер иначе не переключается.</small></label>
    <label class="f"><span class="t"><span>Запрашивать System Audio Mode</span>
      <input type="checkbox" id="use_sam"></span>
      <small>Звук на колонки ресивера, а не на ТВ.</small></label>
    <label class="f"><span class="t"><span>ТВ в выключенном состоянии отвечает по CEC</span>
      <input type="checkbox" id="tv_power_reply"></span>
      <small>Если нет — молчание ТВ считается «выключен».</small></label>

    <h3>Громкость</h3>
    <label class="f"><span class="t"><span>Мост управляет громкостью ресивера</span>
      <input type="checkbox" id="volume_control"></span>
      <small>Выключается, если ресивер не сообщает громкость или не слушается кнопок.</small></label>
    <label class="f"><span class="t"><span>Громкость одним сообщением (CEC 2.0)</span>
      <input type="checkbox" id="abs_volume"></span>
      <small>Если ресивер понимает Set Audio Volume Level; иначе — кнопками.</small></label>
    <label class="f"><span class="t"><span>Шаг одного нажатия, ед. шкалы 0–100</span>
      <input type="number" id="vol_step" step="0.01" min="0.05" max="20"></span></label>
    <label class="f"><span class="t"><span>Серии удержания, «нажатий:единиц»</span>
      <input type="text" id="hold_table"></span>
      <small>Сколько единиц проходит громкость за серию из N нажатий без отпускания. Пусто — только
      одиночные нажатия.</small></label>
    <label class="f"><span class="t"><span>Ждать ответа о громкости после включения, с</span>
      <input type="number" id="volume_wait_sec" step="1" min="3" max="180"></span></label>
    <label class="f"><span class="t"><span>Шкала: дБ на дисплее при 0 и при 100</span>
      <span><input type="number" id="vol_min_db" step="0.5" style="width:78px">
            <input type="number" id="vol_max_db" step="0.5" style="width:78px"></span></span>
      <small>Нужна только чтобы цифры совпадали с дисплеем; автоматически не измеряется. Замерить в двух
      точках: дБ = минимум + значение CEC / 100 × (максимум − минимум).</small></label>

    <div class="bar">
      <button type="submit" id="csave">Сохранить калибровку</button>
      <button type="button" class="sec" id="creset">Отменить правки</button>
      <span id="cfmsg"></span>
    </div>
  </form>
</section>

<details>
  <summary>Оборудование</summary>
  <div id="hw"></div>
  <div class="sub" style="margin:10px 0 0">Меняется в файле настроек, после — перезапуск сервиса.</div>
</details>

<details id="logbox">
  <summary>Журнал</summary>
  <pre id="log"></pre>
</details>
</main>

<script>
const $ = id => document.getElementById(id);
const KEYS = ["VOLUME_DB","STANDBY","OFF_SEC","ON_DB","ON_SEC","REARM_SEC","WATCHDOG_SEC","HDMI_AUDIO","WAKE_TV","DEBUG"];
const HW = {CAPTURE:"Захват звука", PLAYBACK:"Вывод звука", RATE:"Частота, Гц", CEC_DEV:"Устройство CEC",
  RECEIVER_LA:"Логический адрес ресивера", OSD_NAME:"Имя на шине CEC", our_pa:"Адрес малины за ресивером",
  CONFIG_FILE:"Файл настроек", CAL_FILE:"Файл калибровки"};
const CKEYS = ["power_on_method","power_wait_sec","switch_method","use_sam","tv_power_reply","volume_control",
  "abs_volume","vol_step","hold_table","volume_wait_sec","vol_min_db","vol_max_db"];
let saved = null, dirty = false, fails = 0, csaved = null, cdirty = false, wasCalib = false;

const db = v => v == null ? "—" : (v > 0 ? "+" : "") + String(v).replace("-", "−") + " дБ";
const span = (cls, text) => { const s = document.createElement("span"); s.className = cls; s.textContent = text; return s; };
const put = (id, ...nodes) => $(id).replaceChildren(...nodes);
function size(b) {
  const g = b / 1073741824;
  return g >= 1 ? g.toFixed(1).replace(".", ",") + " ГБ" : Math.round(b / 1048576) + " МБ";
}
function free(avail, total) {
  const p = avail / total * 100, text = "свободно " + size(avail) + " из " + size(total);
  return span(p < 5 ? "bad" : p < 15 ? "warn" : "", text);
}
function dur(s) {
  const d = Math.floor(s / 86400), h = Math.floor(s % 86400 / 3600), m = Math.floor(s % 3600 / 60);
  return d ? d + " д " + h + " ч" : h ? h + " ч " + m + " мин" : m + " мин";
}

function fill(s) {
  for (const k of KEYS) {
    const el = $(k);
    if (el.type === "checkbox") el.checked = !!s[k]; else el.value = s[k] == null ? "" : s[k];
  }
  saved = s; dirty = false;
}
function collect() {
  const o = {};
  for (const k of KEYS) {
    const el = $(k);
    o[k] = el.type === "checkbox" ? el.checked : (el.value.trim() === "" ? "" : Number(el.value));
  }
  return o;
}

function fillCal(c) {
  for (const k of CKEYS) {
    const el = $(k);
    if (el.type === "checkbox") el.checked = !!c[k]; else el.value = c[k] == null ? "" : c[k];
  }
  csaved = c; cdirty = false;
}
function collectCal() {
  const o = {};
  for (const k of CKEYS) {
    const el = $(k);
    o[k] = el.type === "checkbox" ? el.checked : el.type === "number" ? Number(el.value) : el.value;
  }
  return o;
}
function devText(d) {
  if (!d) return "ещё не опрошен";
  if (!d.present) return span("bad", "не отвечает по CEC");
  return [d.vendor, d.name].filter(Boolean).join(" ") || "отвечает по CEC";
}
function showCal(st) {
  const dv = st.devices || {};
  put("drcv", devText(dv.receiver)); put("dtv", devText(dv.tv));
  const c = st.cal, cb = st.calib;
  $("cwhen").textContent = c.calibrated_at
    ? new Date(c.calibrated_at * 1000).toLocaleString("ru-RU") + (c.receiver_vendor ? " · " + c.receiver_vendor + " " + c.receiver_name : "")
    : "не проводилась (значения по умолчанию или ручные)";
  $("calib").disabled = cb.running;
  if (cb.lines.length) { $("calog").style.display = ""; $("calog").textContent = cb.lines.join("\n"); }
  if (cb.running) { $("cmsg").className = ""; $("cmsg").textContent = "идёт калибровка…"; }
  else if (wasCalib) {
    $("cmsg").className = cb.ok ? "ok" : "bad";
    $("cmsg").textContent = cb.ok ? "Готово, параметры обновлены" : "Не выполнена — см. журнал ниже";
  }
  // после автокалибровки параметры новые — перечитать формы
  if (wasCalib && !cb.running) { fillCal(c); fill(st.settings); }
  else if (csaved === null || !cdirty) fillCal(c);
  wasCalib = cb.running;
}
async function post(url, body) {
  const r = await fetch(url, {method: "POST", headers: {"Content-Type": "application/json"},
                             body: JSON.stringify(body || {})});
  const j = await r.json();
  if (!r.ok) throw new Error(j.error || "ошибка");
  return j;
}

function show(st) {
  showCal(st);
  $("sub").textContent = st.host + " · сервис работает " + dur(st.uptime);
  put("alice", st.playing ? span("ok", "играет")
     : st.active ? "тишина, до выключения " + st.off_in + " с" : "тишина");
  const pct = v => Math.max(0, Math.min(100, (v + 80) / 80 * 100));
  $("lvl").style.width = pct(st.level) + "%";
  $("thr").style.left = "calc(" + pct(st.settings.ON_DB) + "% - 1px)";
  $("lvltxt").textContent = String(st.level).replace("-", "−") + " dBFS";
  const p = st.rcv_power;
  put("rcv", p == null ? "нет ответа" : p === "on" ? span("ok", "включён")
     : p === "standby" ? "выключен" : p);
  put("rvol", p === "on" ? db(st.rcv_vol_db) + (st.rcv_muted ? " · без звука" : "") : "—");
  put("tv", st.tv_on == null ? "нет ответа" : st.tv_on ? span("ok", "включён") : "выключен");
  put("tvvol", db(st.tv_vol_db));
  put("sess", st.session ? span("ok", "да, включила Алиса") : "нет");
  const t = st.throttled, pi = [];
  if (st.temp != null) pi.push(span(st.temp >= 70 ? "bad" : st.temp >= 60 ? "warn" : "", st.temp + " °C"));
  if (t != null) {
    if (t & 0x1) pi.push(span("bad", " · просадка питания"));
    else if (t & 0x10000) pi.push(span("warn", " · были просадки питания"));
    else pi.push(" · питание в норме");
    if (t & 0x8) pi.push(span("bad", " · перегрев, частота снижена"));
    else if (t & 0x80000) pi.push(span("warn", " · был перегрев"));
  }
  put("pi", ...pi);
  const m = st.mem || {};
  put("ram", m.ram_total == null ? "—" : free(m.ram_avail, m.ram_total));
  put("disk", m.disk_total == null ? "—" : free(m.disk_free, m.disk_total));
  $("vlim").textContent = "Допустимо от " + st.limits.vol_min + " до " + st.limits.vol_max + ".";
  $("VOLUME_DB").min = st.limits.vol_min; $("VOLUME_DB").max = st.limits.vol_max;
  put("hw", ...Object.keys(HW).filter(k => st.hw[k] != null).map(k => {
    const r = document.createElement("div"); r.className = "row";
    r.append(span("", HW[k]), span("", String(st.hw[k]))); return r;
  }));
  if ($("logbox").open) {
    const pre = $("log"), bottom = pre.scrollTop + pre.clientHeight >= pre.scrollHeight - 8;
    pre.textContent = st.log.join("\n");
    if (bottom) pre.scrollTop = pre.scrollHeight;
  }
  if (saved === null || !dirty) fill(st.settings);
}

async function poll(live) {
  try {
    const r = await fetch("/api/status" + (live ? "?live=1" : ""));
    show(await r.json()); fails = 0;
  } catch (e) {
    if (++fails >= 3) $("sub").textContent = "нет связи с малиной";
  }
}

$("form").addEventListener("input", () => { dirty = true; $("msg").textContent = ""; });
$("reset").addEventListener("click", () => { if (saved) fill(saved); $("msg").textContent = ""; });
$("logbox").addEventListener("toggle", () => poll(false));
$("form").addEventListener("submit", async e => {
  e.preventDefault();
  const msg = $("msg"); $("save").disabled = true; msg.className = ""; msg.textContent = "сохраняю…";
  try {
    const r = await fetch("/api/settings", {method: "POST",
      headers: {"Content-Type": "application/json"}, body: JSON.stringify(collect())});
    const j = await r.json();
    if (!r.ok) { msg.className = "bad"; msg.textContent = j.error || "ошибка"; }
    else {
      fill(j.settings); msg.className = "ok";
      msg.textContent = j.changed.length ? "Сохранено и применено" : "Изменений нет";
      setTimeout(() => poll(true), 1500);
    }
  } catch (err) { msg.className = "bad"; msg.textContent = "нет связи с малиной"; }
  $("save").disabled = false;
});

$("cform").addEventListener("input", () => { cdirty = true; $("cfmsg").textContent = ""; });
$("creset").addEventListener("click", () => { if (csaved) fillCal(csaved); $("cfmsg").textContent = ""; });
$("cform").addEventListener("submit", async e => {
  e.preventDefault();
  const msg = $("cfmsg"); $("csave").disabled = true; msg.className = ""; msg.textContent = "сохраняю…";
  try {
    const j = await post("/api/calibration", collectCal());
    fillCal(j.cal); msg.className = "ok";
    msg.textContent = j.changed.length ? "Сохранено и применено" : "Изменений нет";
  } catch (err) { msg.className = "bad"; msg.textContent = err.message; }
  $("csave").disabled = false;
});
$("calib").addEventListener("click", async () => {
  if (!confirm("Запустить автокалибровку? Телевизор и ресивер должны быть выключены, Алиса — молчать. " +
               "Мост включит ресивер на 1–2 минуты и перезапишет параметры калибровки.")) return;
  const msg = $("cmsg");
  try { await post("/api/calibrate"); wasCalib = true; msg.className = ""; msg.textContent = "идёт калибровка…"; }
  catch (err) { msg.className = "bad"; msg.textContent = err.message; }
});
$("remember").addEventListener("click", async e => {
  e.preventDefault();
  const msg = $("rmsg"); msg.className = ""; msg.textContent = " читаю…";
  try {
    const j = await post("/api/volume/remember");
    fill(j.settings); msg.className = "ok"; msg.textContent = " запомнено: " + db(j.volume_db);
  } catch (err) { msg.className = "bad"; msg.textContent = " " + err.message; }
});

poll(true);
setInterval(() => { if (!document.hidden) poll(false); }, 1000);
setInterval(() => { if (!document.hidden) poll(true); }, 15000);
</script>
</body>
</html>
"""


if __name__ == "__main__":
    cec_setup()
    state["cal_loaded"] = load_cal()
    state["tv_volume"] = load_tv_volume()
    try:
        with open(OUR_PA_FILE) as f:
            state["our_pa"] = f.read().strip() or None
    except Exception:
        pass
    bg(cec_monitor)
    bg(tv_watch)
    bg(watchdog)
    bg(autostart)
    if WEB_PORT:
        bg(web_server)
    run()
