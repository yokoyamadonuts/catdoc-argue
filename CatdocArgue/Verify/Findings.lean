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

/-- 資料の反論と応答が使う主張(前提、攻める先の主張、応答の `aim` の主張)。 -/
def Argument.dialogueClaims (a : Argument) : List String :=
  (a.objectionsIn .document).flatMap (fun o => o.premises ++ match o.target with
    | .claim y => [y]
    | .support _ => []) ++
  (a.repliesIn .document).flatMap (fun r => r.premises ++ match r.aim with
    | .premise y => [y]
    | _ => [])

/-- どこにも使われない主張(入力の順、重複なし)。 -/
def unusedClaims (a : Argument) : List String :=
  firstOcc (((a.claimsIn .document).filter fun cl =>
    cl.side = .proponent ∧ (cl.role = .premise ∨ cl.role = .intermediate) ∧
      ∀ y ∈ a.idsWithRole .document .conclusion ++ a.dialogueClaims, relevant a cl.id y = false).map (·.id))

/-- (結論, 主張)。結論の入力順、次に主張の入力順。 -/
def chokepoints (a : Argument) : List (String × String) :=
  a.pairsByDrop (a.dropReach (a.idsWithRole .document .intermediate)) (!·)

/-- 資料の結論1つの経路の要約。 -/
structure Route where
  conclusion : String
  reached : Bool
  singleRoute : Bool
  blockedBy : List String
  deriving Repr, DecidableEq

/-- `x` が `c` に関わり、`S`(資料の `reachSet`)のある組の主張である。 -/
def onRoute (a : Argument) (S : List (String × List String)) (x c : String) : Bool :=
  relevant a x c && S.any (·.1 == x)

/-- 結論 `c` の経路の要約。`S` は資料の `reachSet`、`ch` は `chokepoints a`(結論ごとに計算し直さない)。 -/
def Argument.routeOf (a : Argument) (S : List (String × List String)) (ch : List (String × String))
    (c : String) : Route :=
  { conclusion := c,
    reached := decide ((c, []) ∈ S),
    singleRoute := decide ((c, []) ∈ S) &&
      (a.idsWithRole .document .intermediate).all fun x => !onRoute a S x c || decide ((c, x) ∈ ch),
    blockedBy := if (c, []) ∈ S then [] else
      firstOcc (((a.claimsIn .document).filter fun cl =>
        relevant a cl.id c = true ∧ cl.role ≠ .premise ∧ cl.role ≠ .supposition ∧
          ∀ s ∈ a.supportsIn .document, s.conclusion ≠ cl.id).map (·.id)) }

/-- 資料の結論ごとの経路の要約(入力の順)。 -/
def routes (a : Argument) : List Route :=
  (a.idsWithRole .document .conclusion).map (a.routeOf (reachSet a .document) (chokepoints a))

end CatdocArgue
