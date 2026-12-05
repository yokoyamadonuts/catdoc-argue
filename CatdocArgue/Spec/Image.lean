import CatdocArgue.Spec.Tree

/-! # 型の射の像になる木

論証の型の射 `f : r1, …, rn → r` を資料に対応させるとき、`f` の像は、資料の支えの木である。
`ImageOK a ins c t` は、木 `t` が、入力の像 `ins`(`F(r1), …, F(rn)`)から出力の像 `c`(`F(r)`)への
射の像になっていることをいう:

1. 木の根が `c`。
2. 節はすべて、提案も含めた見方の支え(ID が一致する最初の支え)で、子の根が支えの前提に順に一致する。
3. 葉は、`ins` のどれかか、役割が前提か仮定の主張。
4. 開いた仮定(`Tree.opens`)が、根で空。射の入力でない仮定の葉が、開いた仮定になる。
5. `ins` の主張は、すべて葉に現れる(資料の前提を余分に葉にしてもよい)。

射が解消する役割の像が、どれかの節の支えの `discharges` にあること(`Tree.discharged`)は、
照らし合わせの検査(`Spec/Match.lean`)で見る。

提案も含めた見方の支えは、入力の支えのすべてである(`supportsIn .withProposals = supports`)ので、
ここでは `a.supports` をそのまま使う。主張も同じ。 -/

namespace CatdocArgue

/-- ID が `sid` の支え(最初のもの)。 -/
def Argument.supportById (a : Argument) (sid : String) : Option Support :=
  a.supports.find? (·.id = sid)

/-- ID が `sid` の支えが解消する仮定(支えがなければ空)。 -/
def Argument.dischargesOf (a : Argument) (sid : String) : List String :=
  ((a.supportById sid).map (·.discharges)).getD []

/-- `x` は、役割が仮定の主張。 -/
def Argument.IsSupposition (a : Argument) (x : String) : Prop :=
  ∃ cl ∈ a.claims, cl.id = x ∧ cl.role = .supposition

/-- `x` は、木の葉にできる主張(役割が前提か仮定)。 -/
def Argument.LeafClaim (a : Argument) (x : String) : Prop :=
  ∃ cl ∈ a.claims, cl.id = x ∧ (cl.role = .premise ∨ cl.role = .supposition)

instance (a : Argument) (x : String) : Decidable (a.IsSupposition x) := by
  unfold Argument.IsSupposition; exact inferInstance

instance (a : Argument) (x : String) : Decidable (a.LeafClaim x) := by
  unfold Argument.LeafClaim; exact inferInstance

/-- 木の葉の主張(左から順に)。 -/
def Tree.leaves : Tree → List String
  | .leaf x => [x]
  | .node _ kids => kids.flatMap fun k => k.leaves

/-- 木の節の支えが解消する仮定を集めたもの。 -/
def Tree.discharged (a : Argument) : Tree → List String
  | .leaf _ => []
  | .node sid kids => a.dischargesOf sid ++ kids.flatMap fun k => k.discharged a

/-- 開いた仮定:射の入力(`ins`)でない仮定の葉から始め、節ごとに、子の開いた仮定を連結し、
節の支えが解消するものを除いたもの。 -/
def Tree.opens (a : Argument) (ins : List String) : Tree → List String
  | .leaf x => if x ∉ ins ∧ a.IsSupposition x then [x] else []
  | .node sid kids => (kids.flatMap fun k => k.opens a ins).filter (· ∉ a.dischargesOf sid)

/-- 木の作りが整っている:節はすべて支えで、子の根が支えの前提に順に一致し、葉は `ins` のどれかか、
役割が前提か仮定の主張。 -/
inductive Tree.WellBuilt (a : Argument) (ins : List String) : Tree → Prop
  | leaf {x : String} : x ∈ ins ∨ a.LeafClaim x → Tree.WellBuilt a ins (.leaf x)
  | node {sid : String} {kids : List Tree} (s : Support) :
      a.supportById sid = some s → kids.map (·.root a) = s.premises.map some →
      (∀ k ∈ kids, Tree.WellBuilt a ins k) → Tree.WellBuilt a ins (.node sid kids)

/-- 木 `t` は、入力の像 `ins` から出力の像 `c` への射の像である(上の 1〜5)。 -/
def ImageOK (a : Argument) (ins : List String) (c : String) (t : Tree) : Prop :=
  t.WellBuilt a ins ∧ t.root a = some c ∧ t.opens a ins = [] ∧ ∀ x ∈ ins, x ∈ t.leaves

/-- 木 `t` の葉 `x` を、すべて木 `u` に置き換える。 -/
def Tree.graft : Tree → String → Tree → Tree
  | .leaf y, x, u => if y = x then u else .leaf y
  | .node s kids, x, u => .node s (kids.map fun k => k.graft x u)

end CatdocArgue
