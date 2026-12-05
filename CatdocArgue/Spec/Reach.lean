import CatdocArgue.Data

/-! # 「届く」の定義

論証を多圏として読む。主張が対象、支え「前提の列 → 結論」が生成元の射で、合成は、支えの前提の1つを、
その前提を結論とする別の支えで置き換えることである。`Reach a v c Γ` は、見方 `v` の要素だけを使い、
前提と仮定から支えを合成して `c` に至り、そのとき仮定 `Γ` が開いたまま残ることをいう。
仮定がすべて解消されていれば(`Γ = []`)、`c` に「届く」(`Reached`)。

`Reach` は、3つの規則で閉じた関係(`Closed`)のうちいちばん小さいものとして定義する。

開いた仮定の列 `Γ` は、いつも `norm` した形で持つ:見方の中の仮定の ID を入力の順に並べ、そのうち
`Γ` にあるものだけを残した列(重複なし)。同じ仮定の集まりは、いつも同じ列になる。 -/

namespace CatdocArgue

/-- 資料に書かれたものだけを見るか、AI の提案も含めて見るか。 -/
inductive View
  | document
  | withProposals
  deriving Repr, DecidableEq

/-- 見方 `v` で使う要素か。`document` なら出どころが資料のものだけ。 -/
def Origin.inView (o : Origin) : View → Bool
  | .document => o.isDocument
  | .withProposals => true

namespace Argument

def claimsIn (a : Argument) (v : View) : List Claim := a.claims.filter (·.origin.inView v)
def supportsIn (a : Argument) (v : View) : List Support := a.supports.filter (·.origin.inView v)
def objectionsIn (a : Argument) (v : View) : List Objection := a.objections.filter (·.origin.inView v)
def repliesIn (a : Argument) (v : View) : List Reply := a.replies.filter (·.origin.inView v)

/-- 見方 `v` の仮定の ID(入力の順、重複なし)。 -/
def suppositionIds (a : Argument) (v : View) : List String :=
  (((a.claimsIn v).filter (·.role = .supposition)).map (·.id)).eraseDups

/-- 開いた仮定の列の決まった形:`suppositionIds` のうち `xs` にあるものを、その順に残す。 -/
def norm (a : Argument) (v : View) (xs : List String) : List String :=
  (a.suppositionIds v).filter (· ∈ xs)

end Argument

/-- `ps` の各前提 `p` と `Γs` の各列 `Γ` が、順に `R p Γ` を満たす(長さも同じ)。 -/
def Pointwise (R : String → List String → Prop) : List String → List (List String) → Prop
  | [], [] => True
  | p :: ps, Γ :: Γs => R p Γ ∧ Pointwise R ps Γs
  | _, _ => False

/-- `R` が「届く」の3つの規則で閉じている。
1. 見方の中の、役割が前提の主張 `c` について `R c []`。
2. 見方の中の、役割が仮定の主張 `c` について `R c [c]`。
3. 見方の中の支え `s` と、前提ごとの開いた仮定の列 `Γs` について、前提が順に `R p Γ` なら、
   `R s.conclusion (norm (Γs を連結し、s.discharges を除いたもの))`。 -/
structure Closed (a : Argument) (v : View) (R : String → List String → Prop) : Prop where
  premise : ∀ c ∈ a.claimsIn v, c.role = .premise → R c.id []
  supposition : ∀ c ∈ a.claimsIn v, c.role = .supposition → R c.id [c.id]
  support : ∀ s ∈ a.supportsIn v, ∀ Γs : List (List String), Pointwise R s.premises Γs →
    R s.conclusion (a.norm v (Γs.flatten.filter (· ∉ s.discharges)))

/-- `c` に、仮定 `Γ` を開いたまま届く:3つの規則で閉じたどの関係にも `(c, Γ)` が入る。 -/
def Reach (a : Argument) (v : View) (c : String) (Γ : List String) : Prop :=
  ∀ R, Closed a v R → R c Γ

/-- `c` に届く:仮定をすべて解消して `c` に至る。 -/
def Reached (a : Argument) (v : View) (c : String) : Prop := Reach a v c []

end CatdocArgue
