import CatdocArgue.Json
import CatdocArgue.Decode
import CatdocArgue.Report
import CatdocArgue.Encode
import CatdocArgue.Schemes.Builtin

/-! # 書き出しの入口

`catdoc-argue` は stdin のバイト列を `runBytes` に渡し、その結果を stdout に書くだけである
(`Main.lean`)。`runBytes` は UTF-8 として読めれば `run` を呼び、`run` は `argueJson` そのもの。
`argueJson` は、入力が `{"request":"schemes"}` なら組み込みの型の一覧を、そうでなければ論証の検査の結果を返す。

3つの固定(`run_eq_argueJson`、`argueJson_eq`、`runBytes_eq`)は名前の付いた定理にしてある。
`scripts/Axioms.lean` がこの名前で `#print axioms` を取るので、消したり名前を変えたりすると CI で落ちる。
`Main.lean` が `runBytes` だけを呼ぶことは、`scripts/CheckForbidden.lean` の `Main` の検査が確かめる。 -/

namespace CatdocArgue

/-- 入力 JSON を読んで検査し、結果の JSON を返す。型の一覧を求められたら、組み込みの型の一覧を返す。
読めなければ `{"error":"<理由>"}`。 -/
def argueJson (s : String) : String :=
  match decodeRequest s with
  | .ok (.check a) => encodeReport (argue a)
  | .ok .schemes => encodeSchemes builtinSchemes
  | .error e => encodeError e

/-- 書き出しの入口(文字列)。`argueJson` を呼ぶだけ。 -/
def run (input : String) : String := argueJson input

/-- `run` は `argueJson` そのもの。 -/
theorem run_eq_argueJson : run = argueJson := rfl

/-- `argueJson` の中身は `decodeRequest` → `argue` → `encodeReport`(型の一覧なら `encodeSchemes builtinSchemes`)。 -/
theorem argueJson_eq : argueJson = fun s =>
    match decodeRequest s with
    | .ok (.check a) => encodeReport (argue a)
    | .ok .schemes => encodeSchemes builtinSchemes
    | .error e => encodeError e := rfl

/-- stdin のバイト列から出力まで。UTF-8 として読めなければ `{"error":"stdin is not valid UTF-8"}`。 -/
def runBytes (b : ByteArray) : String :=
  match String.fromUTF8? b with
  | some s => run s
  | none => encodeError "stdin is not valid UTF-8"

/-- stdin から `argue` までの鎖全体を、定義の展開で固定する。 -/
theorem runBytes_eq : runBytes = fun b =>
    match String.fromUTF8? b with
    | some s => argueJson s
    | none => encodeError "stdin is not valid UTF-8" := rfl

end CatdocArgue
