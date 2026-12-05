#!/usr/bin/env bash
# Build build/bin/catdoc-argue: a statically linked executable (Lean runtime + Init only).
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"

# 環境変数 CATDOC_COMMIT(Docker では同名の build-arg)があれば、その値をそのまま使う(-dirty は付けない)。
# なければ HEAD を調べ、未コミットの変更があれば -dirty を付ける(--commit が、ビルドしたものと違う commit を名乗らないように)。
if [ -n "${CATDOC_COMMIT:-}" ]; then
  COMMIT="$CATDOC_COMMIT"
elif COMMIT="$(git rev-parse HEAD 2>/dev/null)"; then
  if [ -n "$(git status --porcelain 2>/dev/null)" ]; then COMMIT="$COMMIT-dirty"; fi
else
  COMMIT=unknown
fi
printf 'def BuildInfo.commit : String := "%s"\n' "$COMMIT" > BuildInfo.lean

lake build catdoc-argue
mkdir -p build/bin
cp -f .lake/build/bin/catdoc-argue build/bin/catdoc-argue
strip build/bin/catdoc-argue 2>/dev/null || true
ls -l build/bin/catdoc-argue
