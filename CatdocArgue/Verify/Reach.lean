import CatdocArgue.Spec.Reach

/-! # 「届く」の計算

`reachSet a v` は、`Reach a v` を満たす組 `(c, Γ)` の一覧である。規則1と2の組から始め、各支えについて、
前提ごとにすでにある組を選ぶすべての選び方から規則3の組を作って足す(飽和)。新しい組が出なくなったら止める。

組の数は `(主張の数 + 支えの数) * 2 ^ (仮定の数)` を超えない(主張の ID か支えの結論と、仮定の列の部分列の組
しかない)ので、繰り返しの上限をそれより1大きくとれば、上限までに必ず止まる。これは
`Proofs/Reach.lean` で証明する。 -/

namespace CatdocArgue

/-- 重複を除く(残すのは、それぞれの最後の出現)。 -/
def dedup : List (String × List String) → List (String × List String)
  | [] => []
  | x :: xs => if x ∈ dedup xs then dedup xs else x :: dedup xs

namespace Argument

/-- 規則1と2の組。 -/
def baseSet (a : Argument) (v : View) : List (String × List String) :=
  ((a.claimsIn v).filter (·.role = .premise)).map (fun c => (c.id, [])) ++
  ((a.claimsIn v).filter (·.role = .supposition)).map (fun c => (c.id, [c.id]))

/-- 前提の列 `ps` について、前提ごとに `S` の組を選ぶすべての選び方の、開いた仮定の列の和(`norm` した形)。 -/
def combos (a : Argument) (v : View) (S : List (String × List String)) :
    List String → List (List String)
  | [] => [[]]
  | p :: ps =>
    (S.filter (·.1 = p)).flatMap fun pg => (combos a v S ps).map fun g => a.norm v (pg.2 ++ g)

/-- `S` の組から規則3で1回で作れる組。 -/
def derive (a : Argument) (v : View) (S : List (String × List String)) :
    List (String × List String) :=
  (a.supportsIn v).flatMap fun s =>
    (a.combos v S s.premises).map fun g => (s.conclusion, a.norm v (g.filter (· ∉ s.discharges)))

/-- 飽和。新しい組がなければ止める。 -/
def saturate (a : Argument) (v : View) : Nat → List (String × List String) → List (String × List String)
  | 0, S => S
  | n + 1, S =>
    let new := dedup ((a.derive v S).filter (· ∉ S))
    if new = [] then S else a.saturate v n (S ++ new)

/-- 繰り返しの上限。 -/
def reachFuel (a : Argument) (v : View) : Nat :=
  ((a.claimsIn v).length + (a.supportsIn v).length) * 2 ^ (a.suppositionIds v).length + 1

end Argument

/-- `Reach a v` を満たす組 `(c, Γ)` の一覧。 -/
def reachSet (a : Argument) (v : View) : List (String × List String) :=
  a.saturate v (a.reachFuel v) (dedup (a.baseSet v))

/-- `c` に届くか。 -/
def reached (a : Argument) (v : View) (c : String) : Bool := (c, []) ∈ reachSet a v

end CatdocArgue
