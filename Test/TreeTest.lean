import CatdocArgue.Verify.Tree
import Test.Build

/-! `alternatives`: trees that reach a conclusion and use at least one proposed support. -/

namespace Test.TreeTest
open CatdocArgue Test.Build

def basic : Argument :=
  mk [pc "p" .premise, pc "q" .premise, pc "c" .conclusion] [ps "s1" ["p"] "c", qs "s9" ["q"] "c"]

/-- The paper alone does not reach `c`; the proposal does. -/
def onlyByProposal : Argument :=
  mk [pc "p" .premise, pc "q" .premise, pc "m" .intermediate, pc "c" .conclusion]
    [ps "s1" ["p", "m"] "c", qs "s9" ["q"] "m"]

/-- A cycle `c → m → c` (through a proposal) next to `s9` (Review Focus 1). -/
def withCycle : Argument :=
  mk [pc "p" .premise, pc "q" .premise, pc "m" .intermediate, pc "c" .conclusion]
    [qs "s9" ["q"] "c", ps "s2" ["c"] "m", qs "s3" ["m"] "c"]

/-- A reductio through a proposed step: the supposition is discharged above it. -/
def reductio : Argument :=
  mk [pc "p" .premise, pc "a" .supposition, pc "bot" .intermediate, pc "notA" .conclusion]
    [qs "s1" ["a", "p"] "bot", ps "s2" ["bot"] "notA" ["a"]]

def three (limit : Nat) : Argument :=
  mk [pc "p1" .premise, pc "p2" .premise, pc "p3" .premise, pc "c" .conclusion]
    [qs "s1" ["p1"] "c", qs "s2" ["p2"] "c", qs "s3" ["p3"] "c"] (limit := limit)

def tests : List (String × Bool) := [
  ("basic", alternatives basic == [("c", .node "s9" [.leaf "q"])]),
  ("only_by_proposal", alternatives onlyByProposal ==
    [("c", .node "s1" [.leaf "p", .node "s9" [.leaf "q"]])]),
  ("cycle", alternatives withCycle == [("c", .node "s9" [.leaf "q"])]),
  ("reductio", alternatives reductio ==
    [("notA", .node "s2" [.node "s1" [.leaf "a", .leaf "p"]])]),
  ("limit_2", (alternatives (three 2)).length == 2),
  ("limit_20", alternatives (three 20) ==
    [("c", .node "s1" [.leaf "p1"]), ("c", .node "s2" [.leaf "p2"]), ("c", .node "s3" [.leaf "p3"])])
]

def all : IO (List (String × Bool)) := pure tests

end Test.TreeTest
