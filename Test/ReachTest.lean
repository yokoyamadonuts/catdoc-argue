import CatdocArgue.Verify.Reach
import Test.Build

/-! `reached` and `reachSet` on small hand-written arguments. -/

namespace Test.ReachTest
open CatdocArgue Test.Build

def simple : Argument :=
  mk [pc "p1" .premise, pc "p2" .premise, pc "c" .conclusion] [ps "s1" ["p1", "p2"] "c"]

def reductio (discharges : List String) : Argument :=
  mk [pc "p" .premise, pc "a" .supposition, pc "bot" .intermediate, pc "notA" .conclusion]
    [ps "s1" ["a", "p"] "bot", ps "s2" ["bot"] "notA" discharges]

def proposalOnly : Argument :=
  mk [pc "p" .premise, pc "c" .conclusion] [qs "s9" ["p"] "c"]

def cycle : Argument :=
  mk [pc "a" .intermediate, pc "b" .intermediate] [ps "s1" ["a"] "b", ps "s2" ["b"] "a"]

/-- A cycle next to a supposition (Review Focus 1): the computation stops. -/
def cycleWithSupposition : Argument :=
  mk [pc "p" .premise, pc "s" .supposition, pc "a" .intermediate, pc "b" .intermediate,
      pc "c" .conclusion]
    [ps "s1" ["a"] "b", ps "s2" ["b", "s"] "a", ps "s3" ["s", "p"] "a", ps "s4" ["a"] "c" ["s"]]

def tests : List (String × Bool) := [
  ("simple", reached simple .paper "c"),
  ("reductio_notA", reached (reductio ["a"]) .paper "notA"),
  ("reductio_bot", !reached (reductio ["a"]) .paper "bot"),
  ("reductio_bot_open", ("bot", ["a"]) ∈ reachSet (reductio ["a"]) .paper),
  ("reductio_forgot_discharge", !reached (reductio []) .paper "notA"),
  ("proposal_paper", !reached proposalOnly .paper "c"),
  ("proposal_withProposals", reached proposalOnly .withProposals "c"),
  ("cycle_a", !reached cycle .paper "a"),
  ("cycle_b", !reached cycle .paper "b"),
  ("cycle_with_supposition_c", reached cycleWithSupposition .paper "c"),
  ("cycle_with_supposition_a", !reached cycleWithSupposition .paper "a"),
  ("cycle_with_supposition_a_open", ("a", ["s"]) ∈ reachSet cycleWithSupposition .paper)
]

def all : IO (List (String × Bool)) := pure tests

end Test.ReachTest
