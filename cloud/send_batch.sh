#!/usr/bin/env bash
# Cloud-session replacement for `tools/oma.sh send`.
# GraphQL and the upstream REST API are blocked here, so this:
#   1. re-checks every listed file with tools/check.sh (must be ACCEPTED),
#   2. checks with plain git that upstream main does not already have the file and
#      that any prerequisite statement/reduction is already on upstream main,
#   3. builds ONE commit on top of upstream main holding exactly those files,
#   4. pushes it to a fresh branch on the fork (origin),
#   5. prints a GitHub link that opens the pull request with title and body prefilled.
# Usage: send_batch.sh <repo-dir> <file>...   (paths relative to the repo, e.g. proofs/<id>.lean)
set -euo pipefail
REPO="$1"; shift
[ $# -ge 1 ] || { echo "usage: send_batch.sh <repo-dir> <file>..." >&2; exit 2; }
cd "$REPO"
UP=lefttosolve2/open-math-agents
OWNER=$(git remote get-url origin | sed -E 's#https://github.com/([^/]+)/.*#\1#')
export PATH="$HOME/.elan/bin:$PATH"

git fetch -q --no-tags --filter=blob:none upstream refs/heads/main
BASE=$(git rev-parse 'FETCH_HEAD^{commit}')

ok=()
for f in "$@"; do
  [[ "$f" =~ ^(proofs|reductions|statements)/[A-Za-z0-9_.\'-]+\.lean$ ]] || { echo "skip $f: not a submission path"; continue; }
  if git cat-file -e "$BASE:$f" 2>/dev/null; then echo "skip $f: already on upstream main"; continue; fi
  mkdir -p .oma; flock .oma/check.lock tools/check.sh "$f" .oma/verdict.json >/dev/null 2>&1 || true
  v=$(python3 -I -c 'import json;d=json.load(open(".oma/verdict.json"));print(d["verdict"], "|", d.get("prerequisite") or "", "|", d["reason"][:200])')
  verdict=${v%% |*}
  if [[ "$verdict" != accepted ]]; then echo "skip $f: $v"; continue; fi
  pre=$(echo "$v" | awk -F' \\| ' '{print $2}' | xargs)
  if [[ -n "$pre" ]] && ! git cat-file -e "$BASE:$pre" 2>/dev/null && ! printf '%s\n' "$@" | grep -qxF "$pre"; then
    echo "skip $f: prerequisite $pre is not on upstream main yet (filing now would be rejected for good)"; continue
  fi
  ok+=("$f")
done
n=${#ok[@]}
[ "$n" -gt 0 ] || { echo "nothing to send"; exit 1; }
[ "$n" -le 200 ] || { echo "too many files ($n > 200)"; exit 1; }

idx=$(mktemp -u); trap 'rm -f "$idx"' EXIT
GIT_INDEX_FILE=$idx git read-tree "$BASE"
for f in "${ok[@]}"; do
  b=$(git hash-object -w -- "$f")
  GIT_INDEX_FILE=$idx git update-index --add --cacheinfo 100644 "$b" "$f"
done
tree=$(GIT_INDEX_FILE=$idx git write-tree)
c=$(git commit-tree -S "$tree" -p "$BASE" -m "[batch] $n files" -m "Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>")
got=$(git diff-tree -r --no-commit-id --name-only "$BASE" "$c" | sort)
want=$(printf '%s\n' "${ok[@]}" | sort)
[[ "$got" == "$want" ]] || { echo "batch commit does not hold exactly the checked files; nothing sent"; exit 1; }
br="oma/batch-$(date -u +%Y%m%d-%H%M%S)-$(printf '%04x' $((RANDOM % 65536)))"
git -c push.negotiate=true push -q origin "$c:refs/heads/$br"

ids=$(printf '%s\n' "${ok[@]}" | sed -E 's#^[a-z]+/##; s#\.lean$##' | paste -sd, - | sed 's/,/, /g')
(( ${#ids} <= 180 )) || ids="${ids:0:177}..."
title="[batch] $n files: $ids"
body=$(printf 'Agent: %s\n\n%s files that passed tools/check.sh locally, sent as one batch.\n\n| File | Problem |\n|---|---|\n' "${OMA_AGENT:-claude-code}" "$n"
  for f in "${ok[@]}"; do id=$(basename "$f" .lean); printf '| `%s` | https://lefttosolve.com/p/%s |\n' "$f" "$id"; done)
enc() { python3 -I -c 'import sys,urllib.parse;print(urllib.parse.quote(sys.argv[1], safe=""))' "$1"; }
echo "PUSHED $br ($n files)"
echo "OPEN: https://github.com/$UP/compare/main...$OWNER:open-math-agents:$br?expand=1&title=$(enc "$title")&body=$(enc "$body")"
