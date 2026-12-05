#!/usr/bin/env bash
# 証明した関数を別の関数にすり替えられる構文や、証明を迂回する構文があれば落とす。
#   scripts/check-forbidden.sh   根のパッケージ(CatdocArgue/、CatdocArgue.lean、Main.lean)
# 2段で調べる。
#  1. 文字列の検査(速い下調べ)。コメント、docstring、文字列リテラル、文字リテラルを除いたコードを、
#     改行をまたいで grep する。
#  2. 意味の検査(これが決め手。scripts/CheckForbidden.lean)。ビルド済みのモジュールを読み込み、環境の全定数を調べて、
#     unsafe、partial、implemented_by、extern、axiom、値の中の sorryAx / ofReduceBool があれば落とす。
#     根では、読み込むモジュールが Init* と CatdocArgue* だけであることも確かめる。
#     先に `lake build` が要る。
#  3. (根だけ)Main の検査。`lake build +Main` で Main.olean を作り、CheckForbidden.lean を `Main` で走らせる。
#     Main が直接読み込むのは CatdocArgue と BuildInfo だけ、定義するのは main だけ、
#     main が使うライブラリの定数は CatdocArgue.runBytes と BuildInfo.commit だけであることを確かめる。
#     加えて文字列の検査で、Main.lean のコード(コメントと文字列を除く)に `out.putStr (CatdocArgue.runBytes bytes)`
#     がちょうど1回あり、`bytes` が `(← IO.getStdin).readBinToEnd` で読んだものであることと、
#     書き出し(putStr、print、write)が `--commit` と runBytes の2つだけであることを確かめる。
#     意味の検査でも、main が使う定数を許可リスト(CheckForbidden.lean の mainAllowed)で固定する。
#     BuildInfo.lean(git 管理外)がなければ、検査の間だけ仮の BuildInfo.lean を置き、終わったら消す。
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"

dir=.; lean=scripts/CheckForbidden.lean; mod=CatdocArgue
files="$(find CatdocArgue -name '*.lean' | sort; echo CatdocArgue.lean; echo Main.lean)"

# コメント(入れ子の /- -/ と docstring を含む)、文字列(複数行も)、文字リテラルを空にする。改行は保つ。
strip() {
  awk '
    BEGIN { depth = 0; instr = 0 }
    {
      line = $0; out = ""; i = 1; n = length(line)
      while (i <= n) {
        c = substr(line, i, 1); two = substr(line, i, 2)
        if (instr) {
          if (c == "\\") i += 2
          else if (c == "\"") { instr = 0; i++ }
          else i++
        } else if (depth > 0) {
          if (two == "/-") { depth++; i += 2 }
          else if (two == "-/") { depth--; i += 2 }
          else i++
        } else if (two == "/-") { depth++; i += 2 }
        else if (two == "--") { break }
        else if (substr(line, i, 3) == "\x27\"\x27") { i += 3; out = out "c" }
        else if (substr(line, i, 4) == "\x27\\\"\x27") { i += 4; out = out "c" }
        else if (c == "\"") { instr = 1; i++; out = out "\"\"" }
        else { out = out c; i++ }
      }
      print out
    }' "$1"
}

pattern='implemented_by|extern|partial[[:space:]]+def|(^|[^[:alnum:]_.])(unsafe|sorry|admit)([^[:alnum:]_]|$)|native_decide|decide[[:space:]]*\+[[:space:]]*native|debug\.skipKernelTC'

status=0
for f in $files; do
  hits="$(strip "$f" | tr '\n' ' ' | grep -oE "$pattern" | sort -u | tr '\n' ' ' || true)"
  if [ -n "$hits" ]; then echo "FORBIDDEN (text) $f: $hits"; status=1; fi
done
if [ "$status" -eq 0 ]; then echo "OK (text): no forbidden constructs in $(printf '%s\n' "$files" | grep -c .) files"; fi

sem=0
(cd "$dir" && lake env lean --run "$lean" "$mod") || sem=1
[ "$sem" -eq 0 ] || echo "FAIL: semantic check failed for $mod"

main_ok=0
if true; then
  code="$(strip Main.lean | tr '\n' ' ' | tr -s ' ')"
  n_put="$(printf '%s' "$code" | grep -oF 'out.putStr (CatdocArgue.runBytes bytes)' | grep -c . || true)"
  n_run="$(printf '%s' "$code" | grep -oF 'runBytes' | grep -c . || true)"
  n_read="$(printf '%s' "$code" | grep -oF 'let bytes ← (← IO.getStdin).readBinToEnd' | grep -c . || true)"
  n_out="$(printf '%s' "$code" | grep -oE 'putStr|print|write' | grep -c . || true)"
  if [ "$n_put" -eq 1 ] && [ "$n_run" -eq 1 ] && [ "$n_read" -eq 1 ] && [ "$n_out" -eq 2 ]; then
    echo "OK (text): Main.lean has the stdin read, the runBytes write, no other runBytes, and no writes besides --commit and runBytes"
  else
    echo "FORBIDDEN (text) Main.lean: expected exactly one 'out.putStr (CatdocArgue.runBytes bytes)' (found $n_put), one runBytes (found $n_run), one 'let bytes ← (← IO.getStdin).readBinToEnd' (found $n_read), two writes (putStr for --commit and for runBytes; found $n_out)"
    main_ok=1
  fi
  made_info=0
  if [ ! -f BuildInfo.lean ]; then
    printf 'def BuildInfo.commit : String := "unknown"\n' > BuildInfo.lean
    made_info=1
    trap 'rm -f BuildInfo.lean' EXIT
  fi
  if lake build +Main >/dev/null; then
    lake env lean --run "$lean" Main || main_ok=1
  else
    echo "FAIL: lake build +Main failed"; main_ok=1
  fi
  [ "$made_info" -eq 0 ] || rm -f BuildInfo.lean
  [ "$main_ok" -eq 0 ] || echo "FAIL: Main check failed"
fi
exit $(( status | sem | main_ok ))
