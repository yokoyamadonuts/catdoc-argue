import CatdocArgue.Spec.Findings
import CatdocArgue.Spec.WellFormed

/-! # 支えの木と、提案を使う別の経路の定義

支えの木は、多圏の射の合成を書き下したものである。葉は前提か仮定の主張、節は支えで、節の子は支えの
前提に順に対応する。木は AI の提案も含めた見方(`withProposals`)の要素で作る。 -/

namespace CatdocArgue

inductive Tree
  | leaf (claim : String)
  | node (support : String) (kids : List Tree)
  deriving Repr

mutual
def Tree.decEq : (s t : Tree) → Decidable (s = t)
  | .leaf a, .leaf b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse (fun e => by cases e; exact h rfl)
  | .leaf _, .node _ _ => isFalse (fun e => by cases e)
  | .node _ _, .leaf _ => isFalse (fun e => by cases e)
  | .node a ks, .node b ls =>
    if h : a = b then
      match Tree.decEqList ks ls with
      | isTrue h' => isTrue (by subst h; subst h'; rfl)
      | isFalse h' => isFalse (fun e => by cases e; exact h' rfl)
    else isFalse (fun e => by cases e; exact h rfl)
def Tree.decEqList : (ks ls : List Tree) → Decidable (ks = ls)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (fun e => by cases e)
  | _ :: _, [] => isFalse (fun e => by cases e)
  | k :: ks, l :: ls =>
    match Tree.decEq k l, Tree.decEqList ks ls with
    | isTrue h1, isTrue h2 => isTrue (by subst h1; subst h2; rfl)
    | isFalse h1, _ => isFalse (fun e => by cases e; exact h1 rfl)
    | _, isFalse h2 => isFalse (fun e => by cases e; exact h2 rfl)
end

instance : DecidableEq Tree := Tree.decEq

/-- 木の根の主張:葉はその主張、節は(ID が一致する最初の)支えの結論。 -/
def Tree.root (a : Argument) : Tree → Option String
  | .leaf c => some c
  | .node sid _ => (a.supports.find? (·.id = sid)).map (·.conclusion)

/-- 提案の支えの節を1つ以上含むか。 -/
def Tree.usesProposal (a : Argument) : Tree → Bool
  | .leaf _ => false
  | .node sid kids =>
    decide (sid ∈ a.proposedSupportIds) || kids.attach.any fun ⟨k, _⟩ => k.usesProposal a

/-- 提案の支えの節を1つ以上含む。 -/
def Tree.UsesProposal (a : Argument) (t : Tree) : Prop := t.usesProposal a = true

/-- `ps` の各要素、`ks` の各要素、`gs` の各要素が、順に `R p k g` を満たす(長さも同じ)。 -/
def Pointwise3 {β γ : Type} (R : String → β → γ → Prop) :
    List String → List β → List γ → Prop
  | [], [], [] => True
  | p :: ps, k :: ks, g :: gs => R p k g ∧ Pointwise3 R ps ks gs
  | _, _, _ => False

/-- `c` が、提案も含めた見方で、木の葉にできる主張(前提なら開いた仮定は `[]`、仮定なら `[c]`)。 -/
def Argument.IsLeaf (a : Argument) (c : String) (Γ : List String) : Prop :=
  ∃ cl ∈ a.claimsIn .withProposals, cl.id = c ∧
    ((cl.role = .premise ∧ Γ = []) ∨ (cl.role = .supposition ∧ Γ = [c]))

/-- `TreeAt a n path c t Γ`:`t` は、高さ `n` 以下の、主張 `c` に至る支えの木で、開いた仮定が `Γ` である。
`path` は根からここまでの道の上にある主張で、道の上で同じ主張を2回使わない。
- 葉 `c`:`c` は葉にできる主張。
- 節 `s`:`s` は提案も含めた見方の支えで、結論が `c`。子は `s` の前提に順に対応する木(道に `c` を足す)で、
  開いた仮定は、子の開いた仮定を連結し、`s` が解消する仮定を除いたもの。 -/
def TreeAt (a : Argument) : Nat → List String → String → Tree → List String → Prop
  | 0, _, _, _, _ => False
  | _ + 1, path, c, .leaf x, Γ => x = c ∧ c ∉ path ∧ a.IsLeaf c Γ
  | n + 1, path, c, .node sid kids, Γ =>
    c ∉ path ∧ ∃ s ∈ a.supportsIn .withProposals, s.id = sid ∧ s.conclusion = c ∧
      ∃ Γs, Pointwise3 (TreeAt a n (c :: path)) s.premises kids Γs ∧
        Γ = Γs.flatten.filter (· ∉ s.discharges)

/-- `t` は、提案も含めた見方の要素だけで `c` に届く木である:葉は前提か仮定の主張、節の子は支えの前提に
順に対応し、開いた仮定は最後にすべて解消され、根から葉への1本の道で同じ主張を2回使わない。 -/
def Tree.Valid (a : Argument) (c : String) (t : Tree) : Prop := ∃ n, TreeAt a n [] c t []

/-- 提案を使う別の経路:`c` は提案も含めた見方の結論の主張で、`t` は `c` に届く木で、提案の支えを使う。 -/
def Alternative (a : Argument) (c : String) (t : Tree) : Prop :=
  a.HasRole .withProposals .conclusion c ∧ t.Valid a c ∧ t.UsesProposal a

end CatdocArgue
