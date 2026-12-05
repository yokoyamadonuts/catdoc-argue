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
    cl.speaker = .author ∧ cl.role ≠ .premise ∧ cl.role ≠ .supposition ∧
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

end CatdocArgue
