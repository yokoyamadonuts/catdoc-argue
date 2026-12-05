#!/usr/bin/env bash
# 主な定理が、propext / Classical.choice / Quot.sound 以外の公理に依存していたら落とす。
#   scripts/check-axioms.sh   scripts/Axioms.lean に並べた定理(40 個以上。rfl の固定 3 つを含む)
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"

dir=.; file=scripts/Axioms.lean; min=40
allowed="propext Classical.choice Quot.sound"
src="scripts/$(basename "$file")"

out="$(cd "$dir" && lake env lean "$file" 2>&1)" || { printf '%s\n' "$out"; echo "FAIL: lean failed on $file"; exit 1; }
printf '%s\n' "$out"

# 複数行にまたがる出力を1行につなぎ、報告ごとに改行して読む。
reports="$(printf '%s' "$out" | tr '\n' ' ' \
  | sed -E 's/(depends on axioms: \[[^]]*\])/\1\n/g; s/(does not depend on any axioms)/\1\n/g' \
  | sed -E 's/^ +//' | grep -E "depends on axioms|does not depend" || true)"

expected="$(grep -E '^#print axioms ' "$src" | awk '{print $3}')"
n_expected="$(printf '%s\n' "$expected" | grep -c .)"
if [ "$n_expected" -lt "$min" ]; then
  echo "FAIL: $src lists only $n_expected theorems (expected at least $min)"; exit 1
fi

status=0
for name in $expected; do
  line="$(printf '%s\n' "$reports" | grep -F "'$name' " || true)"
  if [ -z "$line" ]; then echo "FAIL: no axioms report for $name"; status=1; continue; fi
  if printf '%s' "$line" | grep -q "does not depend on any axioms"; then continue; fi
  list="$(printf '%s' "$line" | sed -E 's/.*depends on axioms: \[([^]]*)\].*/\1/' | tr ',' ' ')"
  for ax in $list; do
    case " $allowed " in
      *" $ax "*) ;;
      *) echo "FAIL: $name depends on $ax"; status=1 ;;
    esac
  done
done
if [ "$status" -eq 0 ]; then echo "OK: $n_expected theorems depend only on: $allowed"; fi
exit $status
