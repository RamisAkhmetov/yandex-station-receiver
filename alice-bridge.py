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
import base64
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
ON_DB = float(env("ON_DB", "-60"))                # порог сигнала, dBFS (пик)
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
# Перезагрузка малины по расписанию: раз в неделю, день 0 = пн … 6 = вс, время ЧЧ:ММ (время малины).
REBOOT_AUTO = env("REBOOT_AUTO", "1") == "1"
REBOOT_WEEKDAY = int(env("REBOOT_WEEKDAY", "2"))  # 2 = среда
REBOOT_TIME = env("REBOOT_TIME", "05:00")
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


def own_ip():
    """Адрес малины в домашней сети (по нему открывается страница настроек). Пакеты не отправляются."""
    try:
        with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as sk:
            sk.connect(("192.0.2.1", 9))
            return sk.getsockname()[0]
    except OSError:
        return None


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


def give_receiver_to_tv():
    """Явно переключить ресивер на звук ТВ. Обычно это делает сам ТВ, когда включается,
    но ресивер его команду иногда пропускает (она приходит в ту же секунду, что и наша
    серия нажатий громкости) и остаётся на входе малины — ТВ работает без звука.
    System Audio Mode Request с адресом ТВ: по стандарту ресивер переключается на вход
    источника с этим адресом. Сообщение адресовано ресиверу, ТВ его не видит."""
    if not CAL["use_sam"] or tv_is_on() is not True or rcv_power() != "on":
        return   # ТВ уже выключили или ресивер погас — будить его незачем
    log("CEC: переключаю ресивер на звук ТВ")
    cec("--to", RECEIVER_LA, "--system-audio-mode-request", "phys-addr=0.0.0.0")


def tv_took_over(reason):
    """ТВ забрал ресивер во время сессии Алисы — вернуть громкость ТВ и вход ТВ."""
    with tv_lock:
        if not state.get("session"):
            return
        set_session(False)
        state["we_are_source"] = False
        restore_tv_volume(reason)   # сначала громкость: иначе ТВ заиграет на громкости Алисы
        give_receiver_to_tv()


def wake_receiver_for_tv():
    """ТВ включился, а ресивер остался в standby — ТВ играет без звука. Так бывает, когда
    ресивер перед этим выключил мост: ТВ при включении его не будит. Тот же System Audio
    Mode Request с адресом ТВ включает ресивер и ставит его на звук ТВ.
    Вызывается один раз на включение ТВ: если ресивер потом выключат руками, мост не спорит."""
    with tv_lock:
        if (not CAL["use_sam"] or state.get("session") or state.get("calibrating")
                or tv_is_on() is not True or rcv_power() != "standby"):
            return
        log("CEC: ТВ включён, а ресивер выключен — включаю ресивер на звук ТВ")
        cec("--to", RECEIVER_LA, "--system-audio-mode-request", "phys-addr=0.0.0.0")


TV_WAKE_DELAY = 8   # с: столько ждём, что ТВ разбудит ресивер сам

tv_wake = threading.Event()


def tv_watch():
    """Раз в 10 с (при включённом ТВ — 3 с, или сразу по событию от ТВ) проверяет питание ТВ.
    ТВ включён и источник не мы -> запоминаем громкость ресивера как громкость ТВ.
    ТВ включился во время сессии Алисы -> отдаём ресивер ТВ с его громкостью."""
    tv_was_on = None
    wake_at = None   # когда проверить, что ресивер проснулся вслед за ТВ
    while True:
        # пока ТВ включён — опрос чаще, чтобы поймать последнюю громкость перед выключением
        if tv_was_on is not None or state.get("tv_on") is not None:
            tv_wake.wait(3 if tv_was_on else 10)   # самый первый опрос — сразу после запуска
        elif state.get("tv_asked"):
            tv_wake.wait(3)                        # ТВ пока не ответил — спросить ещё раз скоро
        state["tv_asked"] = True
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
        if tv_on and tv_was_on is False:
            wake_at = time.time() + TV_WAKE_DELAY
        elif not tv_on:
            wake_at = None
        if wake_at is not None and time.time() >= wake_at:
            wake_at = None
            wake_receiver_for_tv()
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
    "REBOOT_AUTO": ("bool",),
    "REBOOT_WEEKDAY": ("int", 0, 6),
    "REBOOT_TIME": ("hhmm",),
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
        if spec[0] == "hhmm":
            m = re.fullmatch(r"(\d{1,2}):(\d{2})", str(v).strip())
            if not m or int(m.group(1)) > 23 or int(m.group(2)) > 59:
                raise ValueError("%s: время в виде ЧЧ:ММ" % key)
            new[key] = "%02d:%02d" % (int(m.group(1)), int(m.group(2)))
            continue
        if spec[0] == "int":
            try:
                if isinstance(v, bool):
                    raise ValueError
                f = float(v)
                if f != int(f) or not spec[1] <= f <= spec[2]:
                    raise ValueError
            except (TypeError, ValueError, OverflowError):
                raise ValueError("%s: допустимо целое от %d до %d" % (key, spec[1], spec[2]))
            new[key] = int(f)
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
        raise CalError("ресивер не отвечает по CEC, включите на нём управление по HDMI (HDMI Control / CEC)")
    cal_log("ресивер: %s %s, питание: %s"
            % (rcv["vendor"] or "?", rcv["name"] or "", rcv["power"] or "нет ответа"))
    cal_log("ТВ: " + ("%s, питание: %s" % (tv["vendor"] or "?", tv["power"] or "нет ответа")
                      if tv["present"] else "не отвечает"))
    if tv["power"] in ("on", "to-on"):
        raise CalError("телевизор включён, выключите его и запустите калибровку снова")
    if state.get("session") or time.monotonic() - state.get("last_signal", 0) < 5:
        raise CalError("Алиса играет, дождитесь тишины и выключения ресивера")
    if rcv["power"] != "standby":
        raise CalError("ресивер включён, выключите его и запустите калибровку снова")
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
            raise CalError("не определился адрес малины за ресивером, "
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
        # один пропущенный ответ (шина занята) — ещё не «нет связи»: держим прошлое значение
        state["rcv_miss"] = 0 if m else state.get("rcv_miss", 0) + 1
        if m or state["rcv_miss"] >= 3:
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
        raise ValueError("идёт автокалибровка, дождитесь её окончания")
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


def post_reboot(data):
    if calib["running"]:
        raise ValueError("идёт автокалибровка, дождитесь её окончания")
    log("веб: перезагрузка малины по кнопке")
    bg(lambda: (time.sleep(2), reboot_now()))   # сначала ответить странице
    return {"rebooting": True}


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
        raise ValueError("ресивер выключен, включите его и выставьте нужную громкость")
    vol = audio_status()[0]
    if vol is None:
        raise ValueError("ресивер не сообщил громкость")
    db = vol_db(vol)
    lo, hi = vol_limits()
    if db > hi:
        raise ValueError("сейчас %g дБ, это выше разрешённого предела %g дБ" % (db, hi))
    changed = apply_settings({"VOLUME_DB": "%g" % db})
    return {"changed": changed, "settings": current_settings(), "volume_db": db}


POST_ROUTES = {
    "/api/settings": post_settings,
    "/api/calibration": post_calibration,
    "/api/calibrate": post_calibrate,
    "/api/volume/remember": post_remember_volume,
    "/api/reboot": post_reboot,
}


# ---------------------------------------------------------------- перезагрузка
REBOOT_WINDOW_SEC = 2 * 3600   # если в назначенное время Алиса играет — ждать тишины до 2 ч


def uptime_sec():
    try:
        with open("/proc/uptime") as f:
            return float(f.read().split()[0])
    except Exception:
        return 0.0


def reboot_now():
    log("перезагрузка малины")
    try:
        subprocess.run(["systemctl", "reboot"], timeout=30)
    except Exception as e:
        log("перезагрузка не удалась:", e)


def reboot_due(now=None):
    """Наступило ли окно плановой перезагрузки: нужный день недели, от REBOOT_TIME
    до REBOOT_TIME + 2 ч. Возвращает момент начала окна (struct_time) или None."""
    t = now or time.localtime()
    try:
        hh, mm = (int(x) for x in REBOOT_TIME.split(":"))
    except ValueError:
        return None
    since = (t.tm_hour * 60 + t.tm_min - hh * 60 - mm) * 60 + t.tm_sec
    if t.tm_wday == REBOOT_WEEKDAY and 0 <= since < REBOOT_WINDOW_SEC:
        return since
    return None


def next_reboot():
    """Ближайшая плановая перезагрузка — для страницы (unix-время) или None."""
    if not REBOOT_AUTO:
        return None
    try:
        hh, mm = (int(x) for x in REBOOT_TIME.split(":"))
    except ValueError:
        return None
    now = time.time()
    t = time.localtime(now)
    days = (REBOOT_WEEKDAY - t.tm_wday) % 7
    base = time.mktime((t.tm_year, t.tm_mon, t.tm_mday + days, hh, mm, 0, 0, 0, -1))
    if base <= now:
        # окно идёт и перезагрузки ещё не было (ждём тишины) — она «сейчас»; иначе через неделю
        pending = reboot_due(t) is not None and uptime_sec() > REBOOT_WINDOW_SEC + 600
        if not pending:
            base = time.mktime((t.tm_year, t.tm_mon, t.tm_mday + days + 7, hh, mm, 0, 0, 0, -1))
    return int(base)


def reboot_scheduler():
    """Плановая перезагрузка. Не во время музыки, сессии Алисы или калибровки: ждёт
    тишины внутри двухчасового окна. Не повторяется: после перезагрузки аптайм мал."""
    waiting = False
    while True:
        time.sleep(30)
        if not REBOOT_AUTO or reboot_due() is None:
            waiting = False
            continue
        if uptime_sec() < REBOOT_WINDOW_SEC + 600:
            continue   # уже перезагружались в этом окне
        busy = (state.get("session") or state.get("calibrating") or reclaim_lock.locked()
                or time.monotonic() - state.get("last_signal", 0) < OFF_SEC)
        if busy:
            if not waiting:
                log("плановая перезагрузка: Алиса играет или ресивер занят — жду тишины")
                waiting = True
            continue
        log("плановая перезагрузка по расписанию")
        reboot_now()
        time.sleep(600)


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
        "ip": own_ip(),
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
        "next_reboot": next_reboot(),
        "pi_uptime": int(uptime_sec()),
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


# Иконки страницы (логотип iLeanSystems), встроены в файл, чтобы сервис оставался одним файлом.
ICONS = {
    "/favicon-32x32.png": base64.b64decode("""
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
AABJRU5ErkJggg==
"""),
    "/apple-touch-icon.png": base64.b64decode("""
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
"""),
}
ICONS["/favicon.ico"] = ICONS["/favicon-32x32.png"]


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
        elif path in ICONS:
            self.send_response(200)
            self.send_header("Content-Type", "image/png")
            self.send_header("Content-Length", str(len(ICONS[path])))
            self.send_header("Cache-Control", "max-age=86400")
            self.end_headers()
            self.wfile.write(ICONS[path])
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
<meta name="viewport" content="width=device-width, initial-scale=1, viewport-fit=cover">
<meta name="theme-color" content="#1b1f27">
<title>Мост Алисы</title>
<link rel="icon" type="image/png" sizes="32x32" href="/favicon-32x32.png">
<link rel="apple-touch-icon" href="/apple-touch-icon.png">
<style>
/* Одна колонка под телефон: панель-«дисплей» ресивера, главные настройки, остальное — в свёрнутых разделах */
:root {
  /* палитра iLeanSystems (как в веб-интерфейсе центрального модуля) */
  --bg:#f7f8fa; --surface:#ffffff; --sunk:#eef0f4; --fg:#14181f; --muted:#5b6474; --line:#e2e6ec;
  --accent:#c60f49; --accent-fg:#ffffff; --ok:#1e9e63; --warn:#9a6a0c; --bad:#d4544f;
  --display:#1b1f27; --display-fg:#e8ebf0; --display-dim:#b6bdc9; --display-glow:#2fbf7a; --track:#2c3440; --mark:#ff4a7a;
  --font:system-ui,-apple-system,"Segoe UI",Roboto,"Helvetica Neue",Arial,sans-serif;
  --mono:ui-monospace,"SF Mono",Menlo,Consolas,"Roboto Mono",monospace;
  --r:12px;
}
@media (prefers-color-scheme: dark) { :root:not([data-theme="light"]) {
  --bg:#0f1319; --surface:#171c24; --sunk:#0b0e14; --fg:#e8ebf0; --muted:#9aa3b4; --line:#262d38;
  --accent:#ff4a7a; --accent-fg:#ffffff; --ok:#2fbf7a; --warn:#f0b43c; --bad:#ff6b62;
  --display:#0b0e14; --display-fg:#e8ebf0; --display-dim:#9aa3b4; --display-glow:#2fbf7a; --track:#232a35; --mark:#ff4a7a;
  color-scheme:dark; } }
:root[data-theme="dark"] {
  --bg:#0f1319; --surface:#171c24; --sunk:#0b0e14; --fg:#e8ebf0; --muted:#9aa3b4; --line:#262d38;
  --accent:#ff4a7a; --accent-fg:#ffffff; --ok:#2fbf7a; --warn:#f0b43c; --bad:#ff6b62;
  --display:#0b0e14; --display-fg:#e8ebf0; --display-dim:#9aa3b4; --display-glow:#2fbf7a; --track:#232a35; --mark:#ff4a7a;
  color-scheme:dark; }

* { box-sizing:border-box; }
html { -webkit-text-size-adjust:100%; }
body { margin:0; background:var(--bg); color:var(--fg); font:16px/1.45 var(--font); }
main { max-width:560px; margin:0 auto; display:flex; flex-direction:column; gap:14px;
       padding-left:max(16px, env(safe-area-inset-left, 0px)); padding-right:max(16px, env(safe-area-inset-right, 0px));
       padding-block:calc(12px + env(safe-area-inset-top, 0px)) calc(96px + env(safe-area-inset-bottom, 0px)); }
[hidden] { display:none !important; }
.ok { color:var(--ok); } .warn { color:var(--warn); } .bad { color:var(--bad); }
.num { font-variant-numeric:tabular-nums; }

/* шапка */
header { display:flex; align-items:center; gap:10px; }
header h1 { margin:0; font-size:20px; letter-spacing:-.01em; }
header .sub { margin-left:auto; font-size:13px; color:var(--muted); text-align:right; display:flex; align-items:center; gap:6px; }
.dot { width:8px; height:8px; border-radius:50%; background:var(--ok); flex:none; }
.dot.off { background:var(--bad); }

/* дисплей ресивера */
.display { background:var(--display); color:var(--display-fg); border-radius:16px; padding:16px 18px 14px;
           display:flex; flex-direction:column; gap:12px; }
.display .top { display:flex; justify-content:space-between; align-items:baseline; gap:12px;
                font:600 11px/1 var(--mono); letter-spacing:.14em; text-transform:uppercase; color:var(--display-dim); }
.display .top b { font-weight:600; color:var(--display-fg); }
.readout { display:flex; align-items:baseline; gap:8px; font-family:var(--mono); font-variant-numeric:tabular-nums; }
.readout .v { font-size:34px; line-height:1; font-weight:500; letter-spacing:-.03em; color:var(--display-glow); }
.readout .u { font-size:15px; color:var(--display-dim); }
.readout.off .v { color:var(--display-dim); font-size:24px; letter-spacing:0; }
.readout-note { font-size:13px; color:var(--display-dim); min-height:1.2em; }
.duo { display:grid; grid-template-columns:1fr 1fr; border:1px solid rgba(255,255,255,.08); border-radius:12px;
       background:rgba(255,255,255,.04); }
.cell { min-width:0; padding:9px 12px; display:flex; flex-direction:column; gap:3px; }
.cell + .cell { border-left:1px solid rgba(255,255,255,.08); }
.cell .st { display:flex; align-items:center; gap:7px; font-size:14px; color:var(--display-fg); }
.cell .st i { flex:none; width:7px; height:7px; border-radius:50%; background:var(--display-dim); }
.cell.on .st i { background:var(--display-glow); box-shadow:0 0 8px var(--display-glow); }
.cell.wait .st i { background:#f0b43c; }
.cell.err .st i { background:var(--mark); }
.cell .vol { font-size:13px; color:var(--display-dim); }
.meterpad { padding:18px 0; margin:-12px 0; user-select:none; -webkit-user-select:none; }
.meter { position:relative; height:8px; border-radius:4px; background:var(--track); }
.meter i { position:absolute; inset:0 auto 0 0; width:0; border-radius:4px; background:var(--display-glow); opacity:.85; transition:width .15s linear; }
.meter b { position:absolute; top:-9px; bottom:-9px; width:4px; margin-left:-1px; border-radius:2px; background:var(--mark); box-shadow:0 0 0 2px var(--bg, transparent); }
.meter b { cursor:ew-resize; touch-action:none; }
.meter b::after { content:""; position:absolute; inset:-9px -20px; }   /* область захвата 44×44 */
.meter b:hover, .meterpad.drag .meter b { width:6px; margin-left:-2px; }
.meterpad.drag { cursor:ew-resize; }
.scale { display:flex; justify-content:space-between; gap:8px; font:12px/1 var(--mono); color:var(--display-dim);
         font-variant-numeric:tabular-nums; }
@media (prefers-reduced-motion: reduce) { .meter i { transition:none; } }

/* карточки и поля */
.card { background:var(--surface); border:1px solid var(--line); border-radius:var(--r); padding:4px 16px; }
.card h2 { margin:14px 0 2px; font-size:13px; font-weight:600; letter-spacing:.06em; text-transform:uppercase; color:var(--muted); }
.field { display:flex; flex-direction:column; gap:6px; padding:12px 0; border-top:1px solid var(--line); }
.card > .field:first-child, .card h2 + .field, .fold-body > .field:first-child { border-top:0; }
.field .line { display:flex; align-items:center; justify-content:space-between; gap:12px; min-height:44px; }
.field .name { flex:1 1 auto; min-width:0; }
.field .line.wrap { flex-wrap:wrap; justify-content:flex-end; }
.field .line.wrap .name { flex:1 1 200px; }
.thrline { display:flex; align-items:center; justify-content:space-between; gap:12px; margin-top:12px; }
.thrline label { flex:1 1 auto; min-width:0; font-size:14.5px; }
.thrline input[type=number] { color:var(--display-fg); background:transparent; border-color:var(--display-dim); }
.thrhint { display:block; margin-top:6px; color:var(--display-dim); font-size:13px; line-height:1.4; }
.field small { color:var(--muted); font-size:13.5px; line-height:1.4; }
input[type=number], input[type=text], select {
  font:inherit; font-size:16px; color:var(--fg); background:var(--sunk); border:1px solid var(--line);
  border-radius:10px; height:44px; padding:0 12px; min-width:0; }
input[type=number] { width:96px; text-align:right; font-variant-numeric:tabular-nums; }
input[type=text], select { width:min(220px, 52vw); }
input:focus-visible, select:focus-visible, button:focus-visible, summary:focus-visible {
  outline:2px solid var(--accent); outline-offset:2px; }

/* громкость: степпер */
.stepper { display:flex; align-items:center; gap:6px; flex:none; }
.stepper input { width:84px; text-align:center; }
.stepper button { width:44px; height:44px; padding:0; font-size:22px; line-height:1; }

/* переключатель */
.switch { position:relative; width:50px; height:30px; flex:none; }
.switch input { position:absolute; inset:0; opacity:0; margin:0; cursor:pointer; }
.switch span { position:absolute; inset:0; border-radius:999px; background:var(--line); transition:background .15s; pointer-events:none; }
.switch span::after { content:""; position:absolute; top:3px; left:3px; width:24px; height:24px; border-radius:50%;
                      background:#fff; box-shadow:0 1px 3px rgba(0,0,0,.3); transition:transform .15s; }
.switch input:checked + span { background:var(--accent); }
.switch input:checked + span::after { transform:translateX(20px); }
.switch input:focus-visible + span { outline:2px solid var(--accent); outline-offset:2px; }

/* кнопки */
button { font:inherit; font-size:15px; font-weight:600; height:44px; padding:0 18px; border-radius:10px; cursor:pointer;
         border:1px solid var(--accent); background:var(--accent); color:var(--accent-fg); }
button.ghost { background:transparent; color:var(--accent); }
button.quiet { background:var(--sunk); border-color:var(--line); color:var(--fg); font-weight:500; }
button.link { height:auto; padding:6px 0; border:0; background:none; color:var(--accent); font-weight:500; font-size:14px; }
button:disabled { opacity:.5; cursor:default; }
.row-btns { display:flex; flex-wrap:wrap; gap:10px; align-items:center; }

/* свёрнутые разделы */
.folds { display:flex; flex-direction:column; background:var(--surface); border:1px solid var(--line); border-radius:var(--r); overflow:hidden; }
details { border-top:1px solid var(--line); }
details:first-child { border-top:0; }
summary { list-style:none; cursor:pointer; display:flex; align-items:center; gap:10px; min-height:54px; padding:0 16px;
          font-weight:600; }
summary::-webkit-details-marker { display:none; }
summary .hint { margin-left:auto; font-weight:400; font-size:13.5px; color:var(--muted); text-align:right;
                min-width:0; overflow:hidden; text-overflow:ellipsis; white-space:nowrap; }
summary::after { content:""; width:8px; height:8px; flex:none; border-right:2px solid var(--muted); border-bottom:2px solid var(--muted);
                 transform:rotate(45deg); margin:-4px 2px 0 4px; transition:transform .15s; }
details[open] > summary::after { transform:rotate(225deg); margin-top:4px; }
.fold-body { padding:0 16px 14px; }
.fold-body h3 { margin:14px 0 0; font-size:12.5px; font-weight:600; letter-spacing:.06em; text-transform:uppercase; color:var(--muted); }
.kv { display:flex; justify-content:space-between; gap:12px; padding:10px 0; border-top:1px solid var(--line); font-size:15px; }
.kv:first-child { border-top:0; }
.kv > span:first-child { color:var(--muted); }
.kv > span:last-child { text-align:right; font-variant-numeric:tabular-nums; min-width:0; overflow-wrap:anywhere; }
pre { margin:0; max-height:50vh; overflow:auto; background:var(--sunk); border:1px solid var(--line); border-radius:10px;
      padding:10px; font:12px/1.45 var(--mono); white-space:pre-wrap; word-break:break-word; }
.confirm { background:var(--sunk); border:1px solid var(--line); border-radius:10px; padding:12px; display:flex; flex-direction:column; gap:10px; font-size:14.5px; }
.msg { font-size:14px; }

/* панель сохранения */
.savebar { position:fixed; left:0; right:0; bottom:0; z-index:5; background:var(--surface); border-top:1px solid var(--line);
           box-shadow:0 -6px 20px rgba(0,0,0,.08);
           padding:10px max(16px, env(safe-area-inset-right, 0px)) calc(10px + env(safe-area-inset-bottom, 0px)) max(16px, env(safe-area-inset-left, 0px)); }
.savebar .in { max-width:560px; margin:0 auto; display:flex; align-items:center; gap:10px; }
.savebar .msg { flex:1 1 auto; min-width:0; }
</style>
</head>
<body>
<main>
<header>
  <h1>Мост Алисы</h1>
  <div class="sub"><span class="dot" id="conn"></span><span id="sub">загрузка…</span></div>
</header>

<section class="display" aria-label="Состояние">
  <div class="top"><span>Ресивер: <b id="rcv">...</b></span><span id="rvolnote"></span></div>
  <div class="readout-note">Текущая громкость ресивера</div>
  <div class="readout off" id="readout"><span class="v num" id="rvol">...</span><span class="u" id="rvolu"></span></div>
  <div class="duo">
    <div class="cell" id="alicechip"><div class="st"><i></i><span id="alice">Алиса</span></div><div class="vol" id="rnote"></div></div>
    <div class="cell" id="tvchip"><div class="st"><i></i><span id="tv">ТВ</span></div><div class="vol" id="rnotetv"></div></div>
  </div>
  <div>
    <div class="meterpad" id="thrpad" title="Красная метка: порог включения, её можно двигать"><div class="meter" id="meter" aria-hidden="true"><i id="lvl"></i><b id="thr"></b></div></div>
    <div class="scale" style="margin-top:6px"><span id="lvltxt">звук от колонки</span></div>
    <div class="thrline">
      <label for="ON_DB">Порог включения по звуку, dBFS</label>
      <input type="number" id="ON_DB" form="form" step="1" min="-80" max="0">
    </div>
    <small class="thrhint">Звук громче порога включает ресивер. Порог двигается красной меткой или вводится числом. Молчащая колонка даёт около −62.</small>
  </div>
</section>

<form id="form" novalidate>
<section class="card">
  <div class="field">
    <div class="line wrap">
      <label class="name" for="VOLUME_DB">Выставить громкость на ресивере при включении Алисы, дБ</label>
      <div class="stepper">
        <button type="button" class="quiet" id="voldn" aria-label="Тише на 0,5 дБ">−</button>
        <input type="number" id="VOLUME_DB" step="0.5" placeholder="нет">
        <button type="button" class="quiet" id="volup" aria-label="Громче на 0,5 дБ">+</button>
      </div>
    </div>
    <small>Если Алиса уже играет, громкость поменяется сразу. Пустое поле: громкость не трогать.
      <span id="vlim"></span></small>
    <div class="row-btns"><button type="button" class="link" id="remember">Подставить громкость, которая сейчас на ресивере</button>
      <span class="msg" id="rmsg"></span></div>
  </div>
  <div class="field">
    <div class="line">
      <label class="name" for="STANDBY">Автовыключение</label>
      <span class="switch"><input type="checkbox" id="STANDBY"><span></span></span>
    </div>
  </div>
  <div class="field">
    <div class="line">
      <label class="name" for="OFF_SEC">Выключать через столько секунд тишины</label>
      <input type="number" id="OFF_SEC" step="1" min="10" max="86400">
    </div>
  </div>
</section>

<div class="folds" id="folds">
  <details id="d-state">
    <summary>Состояние <span class="hint" id="pihint"></span></summary>
    <div class="fold-body">
      <div class="kv"><span>Запомненная громкость телевизора</span><span id="tvvol">...</span></div>
      <div class="kv"><span>Ресивер занят Алисой</span><span id="sess">...</span></div>
      <div class="kv"><span>Заходить в браузере по адресу</span><span id="addr">...</span></div>
      <div class="kv"><span>Температура и питание малины</span><span id="pi">...</span></div>
      <div class="kv"><span>Оперативная память</span><span id="ram">...</span></div>
      <div class="kv"><span>Карта памяти</span><span id="disk">...</span></div>
    </div>
  </details>

  <details id="d-signal">
    <summary>Чувствительность <span class="hint"></span></summary>
    <div class="fold-body">
      <div class="field">
        <div class="line"><label class="name" for="ON_SEC">Сколько секунд должен длиться звук, чтобы включить ресивер</label>
          <input type="number" id="ON_SEC" step="0.05" min="0.05" max="10"></div>
      </div>
      <div class="field">
        <div class="line"><label class="name" for="REARM_SEC">Пауза в секундах, после которой ресивер включается заново</label>
          <input type="number" id="REARM_SEC" step="1" min="1" max="600"></div>
        <small>Если Алиса молчала дольше, мост снова включит ресивер и переключит вход.</small>
      </div>
    </div>
  </details>

  <details id="d-extra">
    <summary>Дополнительно <span class="hint"></span></summary>
    <div class="fold-body">
      <div class="field">
        <div class="line"><label class="name" for="WATCHDOG_SEC">Раз во сколько секунд проверять, что ресивер включён</label>
          <input type="number" id="WATCHDOG_SEC" step="1" min="0" max="3600"></div>
        <small>Работает, пока играет Алиса. Если ресивер выключили, мост включит его снова. 0: не проверять.</small>
      </div>
      <div class="field">
        <div class="line"><label class="name" for="HDMI_AUDIO">Передавать звук на ресивер по HDMI</label>
          <span class="switch"><input type="checkbox" id="HDMI_AUDIO"><span></span></span></div>
        <small>Выключите, если колонка подключена кабелем к аналоговому входу ресивера. Малина тогда только следит за звуком.</small>
      </div>
      <div class="field">
        <div class="line"><label class="name" for="WAKE_TV">Включать и выключать телевизор</label>
          <span class="switch"><input type="checkbox" id="WAKE_TV"><span></span></span></div>
      </div>
      <div class="field">
        <div class="line"><label class="name" for="DEBUG">Записывать уровень звука в журнал</label>
          <span class="switch"><input type="checkbox" id="DEBUG"><span></span></span></div>
        <small>Пишет раз в секунду. Нужно только при подборе порога, потом выключите.</small>
      </div>
    </div>
  </details>

  <details id="d-reboot">
    <summary>Перезагрузка <span class="hint" id="rbhint"></span></summary>
    <div class="fold-body">
      <div class="field">
        <div class="line"><label class="name" for="REBOOT_AUTO">Перезагружать раз в неделю</label>
          <span class="switch"><input type="checkbox" id="REBOOT_AUTO"><span></span></span></div>
        <small>Если в это время играет Алиса, перезагрузка подождёт тишины, но не дольше двух часов.</small>
      </div>
      <div class="field">
        <div class="line"><label class="name" for="REBOOT_WEEKDAY">День недели</label>
          <select id="REBOOT_WEEKDAY" style="width:auto">
            <option value="0">понедельник</option><option value="1">вторник</option><option value="2">среда</option>
            <option value="3">четверг</option><option value="4">пятница</option><option value="5">суббота</option>
            <option value="6">воскресенье</option>
          </select></div>
      </div>
      <div class="field">
        <div class="line"><label class="name" for="REBOOT_TIME">Время</label>
          <input type="time" id="REBOOT_TIME" style="width:auto"></div>
        <small id="rbnext"></small>
      </div>
      <div class="field">
        <div class="row-btns"><button type="button" class="quiet" id="reboot">Перезагрузить сейчас</button>
          <span class="msg" id="rbmsg"></span></div>
        <div class="confirm" id="rbconfirm" hidden>
          <span id="rbwarn">Малина перезагрузится, мост будет недоступен около минуты.</span>
          <div class="row-btns"><button type="button" id="rbgo">Перезагрузить</button>
            <button type="button" class="ghost" id="rbno">Отмена</button></div>
        </div>
      </div>
    </div>
  </details>
</div>
</form>

<div class="folds">
  <details id="d-cal">
    <summary>Подстройка под ресивер и телевизор <span class="hint" id="calhint"></span></summary>
    <div class="fold-body">
      <div class="kv"><span>Ресивер</span><span id="drcv">...</span></div>
      <div class="kv"><span>Телевизор</span><span id="dtv">...</span></div>
      <div class="kv"><span>Последняя автокалибровка</span><span id="cwhen">...</span></div>
      <div class="row-btns" style="margin-top:8px">
        <button type="button" id="calib">Запустить автокалибровку</button>
        <span class="msg" id="cmsg"></span>
      </div>
      <div class="confirm" id="calconfirm" hidden style="margin-top:10px">
        <span>Телевизор и ресивер выключены, Алиса молчит? Мост включит ресивер на 1-2 минуты, убавит и вернёт
          громкость, затем выключит. Параметры ниже и порог включения заменятся измеренными.</span>
        <div class="row-btns"><button type="button" id="calgo">Запустить</button>
          <button type="button" class="ghost" id="calno">Отмена</button></div>
      </div>
      <pre id="calog" hidden style="margin-top:10px"></pre>

      <form id="cform" novalidate>
        <h3>Включение и переключение</h3>
        <div class="field">
          <div class="line"><label class="name" for="power_on_method">Как включать ресивер</label>
            <select id="power_on_method">
              <option value="power-on-function">командой включения</option>
              <option value="sam">запросом звука (System Audio)</option>
              <option value="power">кнопкой питания</option>
            </select></div>
        </div>
        <div class="field">
          <div class="line"><label class="name" for="power_wait_sec">Сколько секунд ждать включения</label>
            <input type="number" id="power_wait_sec" step="1" min="3" max="120"></div>
        </div>
        <div class="field">
          <div class="line"><label class="name" for="switch_method">Как переключать вход ресивера</label>
            <select id="switch_method">
              <option value="stream-path">Set Stream Path</option>
              <option value="active-source">Active Source</option>
            </select></div>
          <small>Само не определяется. С Set Stream Path телевизор потом не включается на входе малины.
            Active Source нужен, если ресивер иначе не переключается.</small>
        </div>
        <div class="field">
          <div class="line"><label class="name" for="use_sam">Звук через колонки ресивера</label>
            <span class="switch"><input type="checkbox" id="use_sam"><span></span></span></div>
          <small>Мост просит ресивер играть звук самому, а не отдавать его телевизору. Заодно включает ресивер, если телевизор включили, а ресивер остался выключен.</small>
        </div>
        <div class="field">
          <div class="line"><label class="name" for="tv_power_reply">Выключенный телевизор отвечает на запросы</label>
            <span class="switch"><input type="checkbox" id="tv_power_reply"><span></span></span></div>
          <small>Если нет, молчащий телевизор считается выключенным.</small>
        </div>

        <h3>Громкость</h3>
        <div class="field">
          <div class="line"><label class="name" for="volume_control">Менять громкость ресивера</label>
            <span class="switch"><input type="checkbox" id="volume_control"><span></span></span></div>
        </div>
        <div class="field">
          <div class="line"><label class="name" for="abs_volume">Ставить громкость одной командой (CEC 2.0)</label>
            <span class="switch"><input type="checkbox" id="abs_volume"><span></span></span></div>
        </div>
        <div class="field">
          <div class="line"><label class="name" for="vol_step">На сколько меняет громкость одно нажатие (шкала 0-100)</label>
            <input type="number" id="vol_step" step="0.01" min="0.05" max="20"></div>
        </div>
        <div class="field">
          <label class="name" for="hold_table">Удержание кнопки, в виде нажатий:единиц</label>
          <input type="text" id="hold_table" style="width:100%" autocomplete="off" spellcheck="false">
          <small>На сколько единиц уходит громкость за серию нажатий без отпускания. Пустое поле: только одиночные нажатия.</small>
        </div>
        <div class="field">
          <div class="line"><label class="name" for="volume_wait_sec">Сколько секунд ждать ответа о громкости</label>
            <input type="number" id="volume_wait_sec" step="1" min="3" max="180"></div>
        </div>
        <div class="field">
          <div class="line"><span class="name">Громкость в дБ при 0 и при 100</span>
            <span class="row-btns" style="flex-wrap:nowrap">
              <input type="number" id="vol_min_db" step="0.5" style="width:78px" aria-label="дБ при 0">
              <input type="number" id="vol_max_db" step="0.5" style="width:78px" aria-label="дБ при 100"></span></div>
          <small>Нужно только чтобы цифры совпадали с дисплеем ресивера.</small>
        </div>
        <div class="row-btns" style="margin-top:12px">
          <button type="submit" id="csave">Сохранить калибровку</button>
          <button type="button" class="ghost" id="creset">Отменить</button>
          <span class="msg" id="cfmsg"></span>
        </div>
      </form>
    </div>
  </details>

  <details id="d-hw">
    <summary>Оборудование <span class="hint"></span></summary>
    <div class="fold-body">
      <div id="hw"></div>
      <small style="display:block; color:var(--muted); margin-top:8px">Меняется в файле настроек, после этого перезапустите сервис.</small>
    </div>
  </details>

  <details id="logbox">
    <summary>Журнал <span class="hint"></span></summary>
    <div class="fold-body"><pre id="log"></pre></div>
  </details>
</div>
</main>

<div class="savebar" id="savebar" hidden>
  <div class="in">
    <span class="msg" id="msg">Есть несохранённые изменения</span>
    <button type="button" class="ghost" id="reset">Отменить</button>
    <button type="submit" form="form" id="save">Сохранить</button>
  </div>
</div>

<script>
const $ = id => document.getElementById(id);
const KEYS = ["VOLUME_DB","STANDBY","OFF_SEC","ON_DB","ON_SEC","REARM_SEC","WATCHDOG_SEC","HDMI_AUDIO","WAKE_TV","DEBUG",
  "REBOOT_AUTO","REBOOT_WEEKDAY","REBOOT_TIME"];
const HW = {CAPTURE:"Вход звука", PLAYBACK:"Выход звука", RATE:"Частота, Гц", CEC_DEV:"Устройство CEC",
  RECEIVER_LA:"Номер ресивера на шине CEC", OSD_NAME:"Имя малины на шине CEC", our_pa:"Адрес малины за ресивером",
  CONFIG_FILE:"Файл настроек", CAL_FILE:"Файл калибровки"};
const CKEYS = ["power_on_method","power_wait_sec","switch_method","use_sam","tv_power_reply","volume_control",
  "abs_volume","vol_step","hold_table","volume_wait_sec","vol_min_db","vol_max_db"];
let saved = null, dirty = false, fails = 0, csaved = null, cdirty = false, wasCalib = false, last = null, msgTimer = 0;

const minus = s => String(s).replace("-", "−");
const fmt = (v, d = 1) => minus(Number(v).toFixed(d).replace(".", ","));
const db = v => v == null ? "нет" : (v > 0 ? "+" : "") + fmt(v) + " дБ";
const span = (cls, text) => { const s = document.createElement("span"); s.className = cls; s.textContent = text; return s; };
const put = (id, ...nodes) => $(id).replaceChildren(...nodes);
function size(b) {
  const g = b / 1073741824;
  return g >= 1 ? g.toFixed(1).replace(".", ",") + " ГБ" : Math.round(b / 1048576) + " МБ";
}
function free(avail, total) {
  const p = avail / total * 100;
  return span(p < 5 ? "bad" : p < 15 ? "warn" : "", "свободно " + size(avail) + " из " + size(total));
}
function dur(s) {
  const d = Math.floor(s / 86400), h = Math.floor(s % 86400 / 3600), m = Math.floor(s % 3600 / 60);
  return d ? d + " д " + h + " ч" : h ? h + " ч " + m + " мин" : m + " мин";
}

/* ---------- основные настройки ---------- */
function fill(s) {
  for (const k of KEYS) {
    const el = $(k);
    if (el.type === "checkbox") el.checked = !!s[k]; else el.value = s[k] == null ? "" : s[k];
  }
  saved = s; setDirty(false); syncThr();
}
function syncThr() {
  const v = Number($("ON_DB").value);
  if ($("ON_DB").value.trim() === "" || isNaN(v)) return;
  $("thr").style.left = "calc(" + Math.max(0, Math.min(100, (v + 80) / 80 * 100)) + "% - 1px)";
}
function collect() {
  const o = {};
  for (const k of KEYS) {
    const el = $(k);
    o[k] = el.type === "checkbox" ? el.checked : el.type === "time" ? el.value
         : (el.value.trim() === "" ? "" : Number(el.value));
  }
  return o;
}
function setDirty(v) {
  dirty = v;
  if (v) { clearTimeout(msgTimer); msgTimer = 0; $("savebar").hidden = false; say("", "Есть несохранённые изменения"); $("reset").hidden = false; $("save").hidden = false; }
  else if (!msgTimer) $("savebar").hidden = true;
}
function say(cls, text) { const m = $("msg"); m.className = "msg " + cls; m.textContent = text; }
function flash(cls, text) {
  say(cls, text); $("reset").hidden = true; $("save").hidden = true; $("savebar").hidden = false;
  clearTimeout(msgTimer);
  msgTimer = setTimeout(() => { msgTimer = 0; if (!dirty) $("savebar").hidden = true; }, 2500);
}
function stepVol(d) {
  const el = $("VOLUME_DB");
  let v = el.value.trim() === "" ? (last && last.rcv_vol_db != null ? last.rcv_vol_db : -20) : Number(el.value);
  v = Math.round((v + d) * 2) / 2;
  if (el.min !== "") v = Math.max(Number(el.min), v);
  if (el.max !== "") v = Math.min(Number(el.max), v);
  el.value = v; setDirty(true);
}

/* ---------- калибровка ---------- */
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
  $("cwhen").textContent = c.calibrated_at ? new Date(c.calibrated_at * 1000).toLocaleString("ru-RU") : "не проводилась";
  const r = dv.receiver;
  $("calhint").textContent = cb.running ? "идёт…" : r && r.present ? [r.vendor, r.name].filter(Boolean).join(" ") : "";
  $("calib").disabled = cb.running;
  if (cb.lines.length) { $("calog").hidden = false; $("calog").textContent = cb.lines.join("\n"); }
  const m = $("cmsg");
  if (cb.running) { m.className = "msg"; m.textContent = "идёт калибровка…"; }
  else if (wasCalib) { m.className = "msg " + (cb.ok ? "ok" : "bad"); m.textContent = cb.ok ? "Готово, параметры обновлены" : "Не получилось, причина в журнале ниже"; }
  if (wasCalib && !cb.running) { fillCal(c); fill(st.settings); }
  else if (csaved === null || !cdirty) fillCal(c);
  wasCalib = cb.running;
}
async function post(url, body) {
  const r = await fetch(url, {method: "POST", headers: {"Content-Type": "application/json"}, body: JSON.stringify(body || {})});
  const j = await r.json();
  if (!r.ok) throw new Error(j.error || "ошибка");
  return j;
}

/* ---------- состояние ---------- */
function show(st) {
  last = st;
  showCal(st);
  $("sub").textContent = (st.ip || st.host) + ", работает " + dur(st.uptime);
  $("conn").className = "dot";

  const p = st.rcv_power, on = p === "on";
  $("rcv").textContent = p == null ? "нет ответа" : on ? "включён" : p === "standby" ? "выключен" : p;
  $("readout").className = "readout" + (on && st.rcv_vol_db != null ? "" : " off");
  if (on && st.rcv_vol_db != null) { $("rvol").textContent = (st.rcv_vol_db > 0 ? "+" : "") + fmt(st.rcv_vol_db); $("rvolu").textContent = "дБ"; }
  else { $("rvol").textContent = p == null ? "нет связи" : on ? "..." : "выключен"; $("rvolu").textContent = ""; }
  $("rvolnote").textContent = on && st.rcv_muted ? "без звука" : "";
  const target = st.settings.VOLUME_DB;
  $("rnote").textContent = target != null ? "громкость " + db(target).replace(",0 ", " ") : "громкость не задана";

  const ac = $("alicechip");
  if (st.playing) { ac.className = "cell on"; $("alice").textContent = "Алиса играет"; }
  else if (st.active) { ac.className = "cell wait"; $("alice").textContent = "Алиса: тишина, " + st.off_in + " с"; }
  else { ac.className = "cell"; $("alice").textContent = "Алиса молчит"; }
  const tc = $("tvchip");
  tc.className = "cell" + (st.tv_on ? " on" : st.tv_on == null ? " err" : "");
  $("tv").textContent = st.tv_on == null ? "ТВ не отвечает" : st.tv_on ? "ТВ включён" : "ТВ выключен";

  $("rnotetv").textContent = st.tv_vol_db != null ? "громкость " + db(st.tv_vol_db).replace(",0 ", " ") : "громкости ещё нет";

  const pct = v => Math.max(0, Math.min(100, (v + 80) / 80 * 100));
  $("lvl").style.width = pct(st.level) + "%";
  $("lvltxt").textContent = "звук от колонки " + fmt(st.level) + " dBFS";
  if (!dirty) {
    $("thr").style.left = "calc(" + pct(st.settings.ON_DB) + "% - 1px)";
  }

  put("tvvol", db(st.tv_vol_db));
  put("addr", st.ip ? "http://" + st.ip + "/" : "нет сети");
  put("sess", st.session ? span("ok", "да, включила Алиса") : "нет");
  const t = st.throttled, pi = [];
  let hint = "", hintCls = "";
  if (st.temp != null) { pi.push(span(st.temp >= 70 ? "bad" : st.temp >= 60 ? "warn" : "", st.temp.toString().replace(".", ",") + " °C")); hint = st.temp.toString().replace(".", ",") + " °C"; }
  if (t != null) {
    if (t & 0x1) { pi.push(span("bad", ", просадка питания")); hint += ", питание!"; hintCls = "bad"; }
    else if (t & 0x10000) pi.push(span("warn", ", были просадки питания"));
    else pi.push(", питание в норме");
    if (t & 0x8) { pi.push(span("bad", ", перегрев")); hint += ", перегрев!"; hintCls = "bad"; }
    else if (t & 0x80000) pi.push(span("warn", ", был перегрев"));
  }
  put("pi", ...pi);
  $("pihint").className = "hint " + hintCls; $("pihint").textContent = hint;
  const m = st.mem || {};
  put("ram", m.ram_total == null ? "нет данных" : free(m.ram_avail, m.ram_total));
  put("disk", m.disk_total == null ? "нет данных" : free(m.disk_free, m.disk_total));

  if (st.next_reboot) {
    const d = new Date(st.next_reboot * 1000);
    const when = d.toLocaleDateString("ru-RU", {weekday: "short", day: "numeric", month: "short"}) + ", "
               + d.toLocaleTimeString("ru-RU", {hour: "2-digit", minute: "2-digit"});
    $("rbhint").textContent = when; $("rbnext").textContent = "Следующая: " + when + " по часам малины.";
  } else { $("rbhint").textContent = "расписание выключено"; $("rbnext").textContent = ""; }
  $("vlim").textContent = "Допустимо от " + minus(st.limits.vol_min) + " до " + minus(st.limits.vol_max) + ".";
  $("VOLUME_DB").min = st.limits.vol_min; $("VOLUME_DB").max = st.limits.vol_max;
  if ($("d-hw").open) put("hw", ...Object.keys(HW).filter(k => st.hw[k] != null).map(k => {
    const r = document.createElement("div"); r.className = "kv";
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
    if (++fails >= 3) { $("sub").textContent = "нет связи с малиной"; $("conn").className = "dot off"; }
  }
}

/* ---------- события ---------- */
$("form").addEventListener("input", () => setDirty(true));
{
  const pad = $("thrpad");
  const pick = e => {
    const r = $("meter").getBoundingClientRect();
    const v = Math.round(Math.max(0, Math.min(1, (e.clientX - r.left) / r.width)) * 80 - 80);
    if (String(v) !== $("ON_DB").value) { $("ON_DB").value = v; syncThr(); setDirty(true); }
  };
  const mark = $("thr");
  mark.addEventListener("pointerdown", e => { mark.setPointerCapture(e.pointerId); pad.classList.add("drag"); e.preventDefault(); });
  mark.addEventListener("pointermove", e => { if (pad.classList.contains("drag")) pick(e); });
  for (const t of ["pointerup", "pointercancel"]) mark.addEventListener(t, () => pad.classList.remove("drag"));
}
$("ON_DB").addEventListener("input", () => { syncThr(); setDirty(true); });   // поле вне формы: её событие input сюда не доходит
$("voldn").addEventListener("click", () => stepVol(-0.5));
$("volup").addEventListener("click", () => stepVol(0.5));
$("reset").addEventListener("click", () => { if (saved) fill(saved); });
$("form").addEventListener("submit", async e => {
  e.preventDefault();
  $("save").disabled = true; say("", "сохраняю…");
  try {
    const j = await post("/api/settings", collect());
    dirty = false; fill(j.settings);
    flash("ok", j.changed.length ? "Сохранено и применено" : "Изменений нет");
    setTimeout(() => poll(true), 1500);
  } catch (err) { say("bad", err.message === "Failed to fetch" ? "нет связи с малиной" : err.message); }
  $("save").disabled = false;
});
$("remember").addEventListener("click", async () => {
  const m = $("rmsg"); m.className = "msg"; m.textContent = "читаю…";
  try {
    const j = await post("/api/volume/remember");
    fill(j.settings); m.className = "msg ok"; m.textContent = "запомнено: " + db(j.volume_db);
  } catch (err) { m.className = "msg bad"; m.textContent = err.message; }
});

$("cform").addEventListener("input", () => { cdirty = true; $("cfmsg").textContent = ""; });
$("creset").addEventListener("click", () => { if (csaved) fillCal(csaved); $("cfmsg").textContent = ""; });
$("cform").addEventListener("submit", async e => {
  e.preventDefault();
  const m = $("cfmsg"); $("csave").disabled = true; m.className = "msg"; m.textContent = "сохраняю…";
  try {
    const j = await post("/api/calibration", collectCal());
    fillCal(j.cal); m.className = "msg ok"; m.textContent = j.changed.length ? "Сохранено и применено" : "Изменений нет";
  } catch (err) { m.className = "msg bad"; m.textContent = err.message; }
  $("csave").disabled = false;
});
$("calib").addEventListener("click", () => { $("calconfirm").hidden = false; $("calib").hidden = true; });
$("calno").addEventListener("click", () => { $("calconfirm").hidden = true; $("calib").hidden = false; });
$("calgo").addEventListener("click", async () => {
  $("calconfirm").hidden = true; $("calib").hidden = false;
  const m = $("cmsg");
  try { await post("/api/calibrate"); wasCalib = true; m.className = "msg"; m.textContent = "идёт калибровка…"; }
  catch (err) { m.className = "msg bad"; m.textContent = err.message; }
});

$("reboot").addEventListener("click", () => {
  $("rbwarn").textContent = (last && (last.playing || last.session) ? "Сейчас играет Алиса, ресивер останется включённым. " : "")
    + "Малина перезагрузится, мост будет недоступен около минуты.";
  $("rbconfirm").hidden = false; $("reboot").hidden = true;
});
$("rbno").addEventListener("click", () => { $("rbconfirm").hidden = true; $("reboot").hidden = false; });
$("rbgo").addEventListener("click", async () => {
  $("rbconfirm").hidden = true; $("reboot").hidden = false;
  const m = $("rbmsg");
  try { await post("/api/reboot"); m.className = "msg"; m.textContent = "перезагружается…"; $("reboot").disabled = true;
        setTimeout(() => { $("reboot").disabled = false; m.textContent = ""; }, 90000); }
  catch (err) { m.className = "msg bad"; m.textContent = err.message; }
});

/* открытые разделы запоминаются в этом браузере */
for (const d of document.querySelectorAll("details")) {
  try { if (localStorage.getItem("open:" + d.id) === "1") d.open = true; } catch (e) {}
  d.addEventListener("toggle", () => {
    try { localStorage.setItem("open:" + d.id, d.open ? "1" : "0"); } catch (e) {}
    if (d.open && last) show(last);
  });
}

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
    bg(reboot_scheduler)
    if WEB_PORT:
        bg(web_server)
    run()
