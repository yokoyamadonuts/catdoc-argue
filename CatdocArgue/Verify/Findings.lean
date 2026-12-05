import CatdocArgue.Spec.Findings
import CatdocArgue.Verify.Reach

/-! # 構造の抜け漏れの計算

出力はどれも入力の順で、重複がない(`firstOcc` で、最初の出現だけを残す)。 -/

namespace CatdocArgue

/-- 最初の出現だけを残す。 -/
def firstOcc : List String → List String
  | [] => []
  | x :: xs => x :: (firstOcc xs).filter (· ≠ x)

def ungrounded (a : Argument) (v : View) : List String :=
  firstOcc (((a.claimsIn v).filter fun cl =>
    cl.side = .proponent ∧ cl.role ≠ .premise ∧ cl.role ≠ .supposition ∧
      ∀ s ∈ a.supportsIn v, s.conclusion ≠ cl.id).map (·.id))

namespace Argument

/-- `x` を前提にする、見方の中の支えの結論。 -/
def succs (a : Argument) (v : View) (x : String) : List String :=
  ((a.supportsIn v).filter (x ∈ ·.premises)).map (·.conclusion)

/-- 支えの結論の一覧(`closure` の要素はこの中にある)。 -/
def conclusions (a : Argument) (v : View) : List String := (a.supportsIn v).map (·.conclusion)

/-- `T` から支えを1回たどって着く主張を、新しいものがなくなるまで足す。 -/
def closure (a : Argument) (v : View) : Nat → List String → List String
  | 0, T => T
  | n + 1, T =>
    let new := firstOcc ((T.flatMap (a.succs v)).filter (· ∉ T))
    if new = [] then T else a.closure v n (T ++ new)

/-- `c` から支えを1回以上たどって着く主張。 -/
def reachableFrom (a : Argument) (v : View) (c : String) : List String :=
  a.closure v ((a.conclusions v).length + 1) (firstOcc (a.succs v c))

end Argument

def circular (a : Argument) (v : View) : List String :=
  firstOcc (((a.claimsIn v).map (·.id)).filter fun c => c ∈ a.reachableFrom v c)

def unanswered (a : Argument) (v : View) : List String :=
  firstOcc (((a.objectionsIn v).filter fun x =>
    x.conceded = false ∧ ∀ r ∈ a.repliesIn v, r.objection ≠ x.id).map (·.id))

def conclusionOnly (a : Argument) (v : View) : List String :=
  firstOcc (((a.repliesIn v).filter fun x => x.aim = .conclusion).map (·.id))

/-- 見方 `v` の中の、役割が `r` の主張の ID(入力の順、重複なし)。 -/
def Argument.idsWithRole (a : Argument) (v : View) (r : Role) : List String :=
  firstOcc (((a.claimsIn v).filter (·.role = r)).map (·.id))

/-- 主張を1つずつ除いた論証の、資料の側の `reachSet`(主張ごとに1回だけ計算する)。 -/
def Argument.dropReach (a : Argument) (xs : List String) : List (String × List (String × List String)) :=
  xs.map fun x => (x, reachSet (a.dropClaim x) .document)

/-- 資料の結論 `c` のうち届くものごとに、`drops` の主張 `x` で `keep` を満たすものを、`(c, x)` として並べる。 -/
def Argument.pairsByDrop (a : Argument) (drops : List (String × List (String × List String)))
    (keep : Bool → Bool) : List (String × String) :=
  (a.idsWithRole .document .conclusion).flatMap fun c =>
    if reached a .document c then
      (drops.filter fun d => keep (decide ((c, []) ∈ d.2))).map fun d => (c, d.1)
    else []

/-- `x` が資料の結論 `c` に関わるか(`x = c` か、`x` から支えを1回以上たどって `c` に着く)。 -/
def relevant (a : Argument) (x c : String) : Bool := x == c || c ∈ a.reachableFrom .document x

/-- (結論, 前提)。結論の入力順、次に前提の入力順。前提は結論に関わるものだけ。 -/
def unnecessaryPremises (a : Argument) : List (String × String) :=
  (a.pairsByDrop (a.dropReach (a.idsWithRole .document .premise)) id).filter fun cp =>
    relevant a cp.2 cp.1

/-- どこにも使われない主張(入力の順、重複なし)。 -/
def unusedClaims (a : Argument) : List String :=
  firstOcc (((a.claimsIn .document).filter fun cl =>
    cl.side = .proponent ∧ (cl.role = .premise ∨ cl.role = .intermediate) ∧
      (∀ c ∈ a.idsWithRole .document .conclusion, relevant a cl.id c = false) ∧
      (∀ o ∈ a.objectionsIn .document, cl.id ∉ o.premises ∧ o.target ≠ .claim cl.id) ∧
      (∀ r ∈ a.repliesIn .document, cl.id ∉ r.premises ∧ r.aim ≠ .premise cl.id)).map (·.id))

/-- (結論, 主張)。結論の入力順、次に主張の入力順。 -/
def chokepoints (a : Argument) : List (String × String) :=
  a.pairsByDrop (a.dropReach (a.idsWithRole .document .intermediate)) (!·)

end CatdocArgue
