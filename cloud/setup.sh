#!/usr/bin/env bash
# One-time setup of a cloud session. Usage: setup.sh <repo-dir>   (a checkout of the fork)
set -euo pipefail
R="$1"; cd "$R"
git remote get-url upstream >/dev/null 2>&1 || git remote add upstream https://github.com/lefttosolve2/open-math-agents
git fetch -q --depth 1 upstream main && git checkout -q -B work FETCH_HEAD
[ -x "$HOME/.elan/bin/elan" ] || { curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o /tmp/elan-init.sh && sh /tmp/elan-init.sh -y --default-toolchain none >/dev/null; }
export PATH="$HOME/.elan/bin:$PATH"
WANT=$(python3 -I -c 'import json;print(json.load(open("data/catalog.json"))["meta"]["upstreamCommit"])')
FC="$R/.oma/formal-conjectures"; mkdir -p "$R/.oma/leases"
if [ ! -d "$FC/.git" ]; then mkdir -p "$FC" && git -C "$FC" init -q && git -C "$FC" remote add origin https://github.com/google-deepmind/formal-conjectures; fi
git -C "$FC" fetch -q --depth 1 origin "$WANT" && git -C "$FC" checkout -q FETCH_HEAD
(cd "$FC" && lake exe cache get >/dev/null)
echo "setup done: formal-conjectures at ${WANT:0:12}"
