import CatdocArgue
import BuildInfo

/-- `catdoc-argue`: stdin を最後まで読み、`CatdocArgue.runBytes` の結果を stdout に改行なしで書き、
終了コード 0 で終わる(UTF-8 として読めない入力も `{"error":...}` を書いて 0)。
`catdoc-argue --commit` はビルドした commit を書く。 -/
def main (args : List String) : IO UInt32 := do
  let out ← IO.getStdout
  if args == ["--commit"] then
    out.putStr BuildInfo.commit
    out.flush
    return 0
  let bytes ← (← IO.getStdin).readBinToEnd
  out.putStr (CatdocArgue.runBytes bytes)
  out.flush
  return 0
