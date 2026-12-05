import CatdocArgue.Spec.Image
import CatdocArgue.Error

/-! # 像の木の検査(計算)

`imageErrors a ins c t` は、木の作りの誤り(`structErrors`。木を左から深さ優先でたどった順)があれば
それだけを返す。作りが整っていれば、根の誤り、開いた仮定(`Tree.opens` の順)、葉に現れない入力
(`ins` の順)を、この順に並べる。同じ誤りは1回。定義どおりであることは `Proofs/Image.lean` で証明する。 -/

namespace CatdocArgue

/-- 木の作りの誤り:支えがない節、子の根が前提に合わない節、葉にできない葉。 -/
def structErrors (a : Argument) (ins : List String) : Tree → List ImageError
  | .leaf x => if x ∈ ins ∨ a.LeafClaim x then [] else [.badLeaf x]
  | .node sid kids =>
    (match a.supportById sid with
     | none => [.undefinedSupport sid]
     | some s => if kids.map (·.root a) = s.premises.map some then [] else [.wrongChildren sid]) ++
    kids.flatMap fun k => structErrors a ins k

/-- 作りが整った木についての誤り:根、開いた仮定、葉に現れない入力。 -/
def shapeErrors (a : Argument) (ins : List String) (c : String) (t : Tree) : List ImageError :=
  (match t.root a with
   | some r => if r = c then [] else [.wrongRoot r c]
   | none => []) ++
  (t.opens a ins).map .openSupposition ++
  (ins.filter (· ∉ t.leaves)).map .missingInput

/-- 木 `t` が、入力の像 `ins` から出力の像 `c` への射の像でない理由の一覧(同じ誤りは1回)。 -/
def imageErrors (a : Argument) (ins : List String) (c : String) (t : Tree) : List ImageError :=
  (match structErrors a ins t with
   | [] => shapeErrors a ins c t
   | es => es).eraseDups

end CatdocArgue
