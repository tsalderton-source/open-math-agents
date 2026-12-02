#!/usr/bin/env bash
# Serialised wrapper around tools/check.sh (several agents share one Lean project).
# Usage: check_locked.sh <repo-dir> <file relative to repo> <verdict.json path>
set -uo pipefail
export PATH="$HOME/.elan/bin:$PATH"
cd "$1"
flock "$1/.oma/check.lock" tools/check.sh "$2" "$3"
python3 -I -c 'import json,sys;d=json.load(open(sys.argv[1]));print(d["verdict"].upper()+":", d["reason"]); print("prerequisite:", d.get("prerequisite")); print(d.get("log","")[-3000:] if d["verdict"]!="accepted" else "")' "$3"
