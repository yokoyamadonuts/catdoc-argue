import CatdocArgue.Verify.Reach
import Test.Build

/-! `reached` and `reachSet` on small hand-written arguments. -/

namespace Test.ReachTest
open CatdocArgue Test.Build

def simple : Argument :=
  mk [dc "p1" .premise, dc "p2" .premise, dc "c" .conclusion] [ds "s1" ["p1", "p2"] "c"]

def reductio (discharges : List String) : Argument :=
  mk [dc "p" .premise, dc "a" .supposition, dc "bot" .intermediate, dc "notA" .conclusion]
    [ds "s1" ["a", "p"] "bot", ds "s2" ["bot"] "notA" discharges]

def proposalOnly : Argument :=
  mk [dc "p" .premise, dc "c" .conclusion] [qs "s9" ["p"] "c"]

def cycle : Argument :=
  mk [dc "a" .intermediate, dc "b" .intermediate] [ds "s1" ["a"] "b", ds "s2" ["b"] "a"]

/-- A cycle next to a supposition (Review Focus 1): the computation stops. -/
def cycleWithSupposition : Argument :=
  mk [dc "p" .premise, dc "s" .supposition, dc "a" .intermediate, dc "b" .intermediate,
      dc "c" .conclusion]
    [ds "s1" ["a"] "b", ds "s2" ["b", "s"] "a", ds "s3" ["s", "p"] "a", ds "s4" ["a"] "c" ["s"]]

def tests : List (String × Bool) := [
  ("simple", reached simple .document "c"),
  ("reductio_notA", reached (reductio ["a"]) .document "notA"),
  ("reductio_bot", !reached (reductio ["a"]) .document "bot"),
  ("reductio_bot_open", ("bot", ["a"]) ∈ reachSet (reductio ["a"]) .document),
  ("reductio_forgot_discharge", !reached (reductio []) .document "notA"),
  ("proposal_document", !reached proposalOnly .document "c"),
  ("proposal_withProposals", reached proposalOnly .withProposals "c"),
  ("cycle_a", !reached cycle .document "a"),
  ("cycle_b", !reached cycle .document "b"),
  ("cycle_with_supposition_c", reached cycleWithSupposition .document "c"),
  ("cycle_with_supposition_a", !reached cycleWithSupposition .document "a"),
  ("cycle_with_supposition_a_open", ("a", ["s"]) ∈ reachSet cycleWithSupposition .document)
]

def all : IO (List (String × Bool)) := pure tests

end Test.ReachTest
