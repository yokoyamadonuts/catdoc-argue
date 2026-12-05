import CatdocArgue.Spec.Reach

/-! # 構造の抜け漏れの定義

見方 `v` の要素だけで、次を述語として書く(計算は `Verify/Findings.lean`)。 -/

namespace CatdocArgue

/-- 根拠のない主張:見方の中の主張で、立場が論じる側、役割が前提でも仮定でもなく、見方の中のどの支えの結論でもない。 -/
def Ungrounded (a : Argument) (v : View) (c : String) : Prop :=
  ∃ cl ∈ a.claimsIn v, cl.id = c ∧ cl.side = .proponent ∧ cl.role ≠ .premise ∧
    cl.role ≠ .supposition ∧ ∀ s ∈ a.supportsIn v, s.conclusion ≠ c

/-- `p` が、見方の中のある支えの前提で、`c` がその支えの結論。 -/
def Edge (a : Argument) (v : View) (p c : String) : Prop :=
  ∃ s ∈ a.supportsIn v, p ∈ s.premises ∧ s.conclusion = c

/-- 論点先取:支えをたどって `c` 自身に戻る。 -/
def Circular (a : Argument) (v : View) (c : String) : Prop := Relation.TransGen (Edge a v) c c

/-- 応答のない反論:見方の中の反論で、認めた印がなく、見方の中のどの応答もそれに応答していない。 -/
def Unanswered (a : Argument) (v : View) (o : String) : Prop :=
  ∃ x ∈ a.objectionsIn v, x.id = o ∧ x.conceded = false ∧ ∀ r ∈ a.repliesIn v, r.objection ≠ o

/-- 結論だけを攻める応答:見方の中の応答で、反論の前提にもつながりにも触れず、反論の結論だけを攻める。 -/
def ConclusionOnly (a : Argument) (v : View) (r : String) : Prop :=
  ∃ x ∈ a.repliesIn v, x.id = r ∧ x.aim = .conclusion

/-- 主張 `x` を除き、結論が `x` の支えも除く。前提に `x` を持つ支えは残るが、`x` に届かないので使えない。 -/
def Argument.dropClaim (a : Argument) (x : String) : Argument :=
  { a with claims := a.claims.filter (·.id ≠ x), supports := a.supports.filter (·.conclusion ≠ x) }

/-- `c` が、見方 `v` の中の、役割が `r` の主張の ID である。 -/
def Argument.HasRole (a : Argument) (v : View) (r : Role) (c : String) : Prop :=
  ∃ cl ∈ a.claimsIn v, cl.id = c ∧ cl.role = r

/-- 反射推移閉包(`Init` にないので、ここで定義する)。 -/
inductive _root_.Relation.ReflTransGen {α : Sort u} (r : α → α → Prop) (a : α) : α → Prop
  | refl : Relation.ReflTransGen r a a
  | tail {b c} : Relation.ReflTransGen r a b → r b c → Relation.ReflTransGen r a c

/-- 関わる:主張 `x` から、資料の支えの前提 → 結論の矢印をたどって `c` に行き着く(`x = c` も含む)。 -/
def Relevant (a : Argument) (x c : String) : Prop := Relation.ReflTransGen (Edge a .document) x c

/-- 要らない前提:資料の結論 `c` に資料の支えだけで届き、資料の前提 `p` は `c` に関わり、`p` を除いても、なお届く。 -/
def Unnecessary (a : Argument) (c p : String) : Prop :=
  a.HasRole .document .conclusion c ∧ Reached a .document c ∧ a.HasRole .document .premise p ∧
    Reached (a.dropClaim p) .document c ∧ Relevant a p c

/-- `y` を、資料の反論が前提か攻める先(`target` の主張)として、または資料の応答が前提か `aim` の主張として使う。 -/
def Argument.UsedInDialogue (a : Argument) (y : String) : Prop :=
  (∃ o ∈ a.objectionsIn .document, y ∈ o.premises ∨ o.target = .claim y) ∨
    (∃ r ∈ a.repliesIn .document, y ∈ r.premises ∨ r.aim = .premise y)

/-- どこにも使われない主張:資料の主張で、立場が論じる側、役割が前提か中間。役割が結論のどの主張にも関わらず、
資料の反論と応答が使うどの主張にも関わらない(`x` 自身が使われるときも、`x` が支えをたどって応答の前提などに
行き着くときも、使われているとする)。 -/
def Unused (a : Argument) (x : String) : Prop :=
  (∃ cl ∈ a.claimsIn .document, cl.id = x ∧ cl.side = .proponent ∧
    (cl.role = .premise ∨ cl.role = .intermediate)) ∧
  (∀ c, a.HasRole .document .conclusion c → ¬ Relevant a x c) ∧
  (∀ y, a.UsedInDialogue y → ¬ Relevant a x y)

/-- すべての経路が通る主張:資料の結論 `c` に資料の支えだけで届き、資料の中間の主張 `x` を除くと届かない。 -/
def Chokepoint (a : Argument) (c x : String) : Prop :=
  a.HasRole .document .conclusion c ∧ Reached a .document c ∧ a.HasRole .document .intermediate x ∧
    ¬ Reached (a.dropClaim x) .document c

/-- 経路の上にある:`x` は結論 `c` に関わり、ある開いた仮定の列のもとで届く(帰謬法の中の主張も入る)。 -/
def OnRoute (a : Argument) (x c : String) : Prop :=
  Relevant a x c ∧ ∃ Γ, Reach a .document x Γ

/-- 経路が1本:資料の結論 `c` に届き、経路の上にある資料の中間の主張が、どれもすべての経路が通る主張である。 -/
def SingleRoute (a : Argument) (c : String) : Prop :=
  Reached a .document c ∧
    ∀ x, a.HasRole .document .intermediate x → OnRoute a x c → Chokepoint a c x

/-- 道をふさいでいる主張:`c` に届かず、`x` は `c` に関わる資料の主張で、役割が前提でも仮定でもなく、
資料のどの支えの結論でもない。 -/
def Blocking (a : Argument) (c x : String) : Prop :=
  ¬ Reached a .document c ∧ Relevant a x c ∧
    ∃ cl ∈ a.claimsIn .document, cl.id = x ∧ cl.role ≠ .premise ∧ cl.role ≠ .supposition ∧
      ∀ s ∈ a.supportsIn .document, s.conclusion ≠ x

end CatdocArgue
