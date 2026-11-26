#!/usr/bin/env bash
# Limit Lake's Lean compiler subprocesses to two on Linux.
set -euo pipefail

if [[ $(uname -s) != Linux ]]; then
    echo "lake-bounded.sh requires Linux and util-linux flock" >&2
    exit 2
fi
command -v flock >/dev/null
real_root=$(lean --print-prefix)
state=$(mktemp -d "${TMPDIR:-/tmp}/g46-lean.XXXXXXXX")
trap 'rm -rf -- "$state"' EXIT

# Lake v4.34.0-rc2 selects <LEAN_SYSROOT>/bin/lean when explicitly overridden.
# Mirror the installation so that the pinned Elan toolchain itself is untouched.
mirror="$state/toolchain"
mkdir -p "$mirror/bin"
for entry in "$real_root"/*; do
    name=${entry##*/}
    if [[ $name != bin ]]; then
        ln -s "$entry" "$mirror/$name"
    fi
done
for entry in "$real_root"/bin/*; do
    name=${entry##*/}
    if [[ $name != lean ]]; then
        ln -s "$entry" "$mirror/bin/$name"
    fi
done

export G46_REAL_LEAN="$real_root/bin/lean"
export G46_SLOT_DIR="$state"
touch "$state/invocations"
cat > "$mirror/bin/lean" <<'LAUNCHER'
#!/usr/bin/env bash
set -euo pipefail
while true; do
    for slot in 0 1; do
        exec 9>"$G46_SLOT_DIR/slot.$slot"
        if flock --nonblock --conflict-exit-code 75 9; then
            printf '%s\n' "$$" >> "$G46_SLOT_DIR/invocations"
            # The replaced process inherits descriptor 9 and keeps the lock.
            exec "$G46_REAL_LEAN" -j1 "$@"
        else
            status=$?
            if [[ $status != 75 ]]; then
                exit "$status"
            fi
        fi
    done
    sleep 0.2
done
LAUNCHER
chmod +x "$mirror/bin/lean"

status=0
LAKE_OVERRIDE_LEAN=true LEAN_SYSROOT="$mirror" "$real_root/bin/lake" "$@" || status=$?
calls=$(wc -l < "$state/invocations")
if ((calls == 0)); then
    echo "The pinned Lake installation did not use its bounded Lean launcher" >&2
    exit 1
fi
printf 'Bounded Lean launcher used for %s calls (at most two concurrent, one thread each)\n' "$calls"
exit "$status"
