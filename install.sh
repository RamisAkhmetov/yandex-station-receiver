#!/bin/sh
# Установка alice-bridge на Raspberry Pi. Запуск из папки с файлами:  sudo sh install.sh
set -e
cd "$(dirname "$0")"

[ "$(id -u)" = 0 ] || { echo "Запусти через sudo: sudo sh install.sh"; exit 1; }

# Файлы могли прийти с Windows с CRLF — убираем \r
for f in alice-bridge.py alice-bridge.service alice-bridge.default; do
    sed -i 's/\r$//' "$f"
done

echo "== пакеты (cec-ctl, arecord/aplay)"
apt-get install -y v4l-utils alsa-utils python3 >/dev/null

echo "== сервис"
install -m755 alice-bridge.py /usr/local/bin/alice-bridge.py
install -m644 alice-bridge.service /etc/systemd/system/alice-bridge.service
if [ -f /etc/default/alice-bridge ]; then
    echo "   /etc/default/alice-bridge уже есть — не трогаю (новый образец: alice-bridge.default)"
else
    install -m644 alice-bridge.default /etc/default/alice-bridge
fi
mkdir -p /var/lib/alice-bridge

echo "== config.txt: не будить ТВ/ресивер по CEC при загрузке"
CFG=/boot/firmware/config.txt
[ -f "$CFG" ] || CFG=/boot/config.txt
if ! grep -q '^hdmi_ignore_cec_init=1' "$CFG"; then
    cp "$CFG" "$CFG.bak"
    printf '\n[all]\n# не будить ТВ/ресивер по CEC при загрузке\nhdmi_ignore_cec_init=1\n' >> "$CFG"
    NEED_REBOOT=1
fi

systemctl daemon-reload
systemctl enable --now alice-bridge
systemctl restart alice-bridge
sleep 3
systemctl --no-pager status alice-bridge | head -5
echo
echo "Готово. Журнал: journalctl -u alice-bridge -f"
[ -n "$NEED_REBOOT" ] && echo "Изменён $CFG — перезагрузи малину: sudo reboot"
exit 0
