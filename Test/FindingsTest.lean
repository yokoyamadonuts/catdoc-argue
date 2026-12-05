import CatdocArgue.Verify.Findings
import Test.Build

/-! The structural findings on one argument with each gap planted on purpose. -/

namespace Test.FindingsTest
open CatdocArgue Test.Build

/-- `u` is ungrounded; `x` (opponent) and `a` (supposition) must not be reported; `k1 → k2 → k1` is a cycle;
`o1` is unanswered, `o2` is conceded, `o3` is answered only by `r1`, which attacks its conclusion. -/
def planted : Argument :=
  mk [dc "p" .premise, dc "a" .supposition, dc "u" .intermediate, dc "x" .intermediate .opponent,
      dc "k1" .intermediate, dc "k2" .intermediate, dc "c" .conclusion, dc "y" .premise .opponent]
    [ds "s0" ["p", "u"] "c", ds "s1" ["k1"] "k2", ds "s2" ["k2"] "k1", ds "s3" ["a"] "c" ["a"]]
    [dobj "o1" ["y"] (.claim "c"), dobj "o2" ["y"] (.claim "u") true, dobj "o3" ["x"] (.support "s0")]
    [drep "r1" ["p"] "o3" .conclusion]

def withProposedReply : Argument :=
  { planted with replies := planted.replies ++ [qrep "r9" ["p"] "o1" (.premise "y")] }

/-- A self-loop and a longer cycle through a claim reached from elsewhere. -/
def loops : Argument :=
  mk [dc "p" .premise, dc "m" .intermediate, dc "n" .intermediate, dc "q" .intermediate]
    [ds "s1" ["m", "p"] "m", ds "s2" ["p"] "n", ds "s3" ["n"] "q", ds "s4" ["q", "p"] "n"]

/-- `p3` feeds nothing that reaches `c`; every route to `c` goes through `m`. -/
def routes : Argument :=
  mk [dc "p1" .premise, dc "p2" .premise, dc "p3" .premise, dc "m" .intermediate,
      dc "p3x" .intermediate, dc "c" .conclusion]
    [ds "s1" ["p1"] "m", ds "s2" ["m", "p2"] "c", ds "s3" ["p3"] "p3x"]

def routesBypass : Argument := { routes with supports := routes.supports ++ [ds "s4" ["p2"] "c"] }

/-- `q` feeds no support; under the old definition it was an unnecessary premise of `c`. -/
def irrelevant : Argument :=
  mk [dc "p1" .premise, dc "p2" .premise, dc "q" .premise, dc "c" .conclusion] [ds "s1" ["p1", "p2"] "c"]

def irrelevantBypass : Argument :=
  { irrelevant with supports := irrelevant.supports ++ [ds "s2" ["p1"] "c"] }

/-- Two conclusions, each with its own premise (Review Focus 4). -/
def twoConclusions : Argument :=
  mk [dc "p1" .premise, dc "p2" .premise, dc "c" .conclusion, dc "d" .conclusion]
    [ds "s1" ["p1"] "c", ds "s2" ["p2"] "d"]

/-- `x` (opponent) is used only by an objection, `y` (proponent) only by a reply (Review Focus 1, 2). -/
def usedByDialogue : Argument :=
  mk [dc "p" .premise, dc "c" .conclusion, dc "x" .premise .opponent, dc "y" .premise, dc "z" .intermediate]
    [ds "s1" ["p"] "c"] [dobj "o1" ["x"] (.claim "c")] [drep "r1" ["y"] "o1" .link]

def tests : List (String × Bool) := [
  ("relevant_refl", relevant irrelevant "c" "c"),
  ("relevant_edge", relevant irrelevant "p1" "c"),
  ("relevant_not", !relevant irrelevant "q" "c"),
  ("relevant_not_backwards", !relevant irrelevant "c" "p1"),
  ("unnecessary_irrelevant", unnecessaryPremises irrelevant == []),
  ("unused_irrelevant", unusedClaims irrelevant == ["q"]),
  ("unnecessary_irrelevant_bypass", unnecessaryPremises irrelevantBypass == [("c", "p2")]),
  ("unnecessary_two_conclusions", unnecessaryPremises twoConclusions == []),
  ("unused_two_conclusions", unusedClaims twoConclusions == []),
  ("unused_dialogue", unusedClaims usedByDialogue == ["z"]),
  ("unnecessary", unnecessaryPremises routes == []),
  ("unused_routes", unusedClaims routes == ["p3", "p3x"]),
  ("chokepoints", chokepoints routes == [("c", "m")]),
  ("unnecessary_bypass", unnecessaryPremises routesBypass == [("c", "p1")]),
  ("chokepoints_bypass", chokepoints routesBypass == []),
  ("ungrounded", ungrounded planted .document == ["u"]),
  ("circular", circular planted .document == ["k1", "k2"]),
  ("unanswered", unanswered planted .document == ["o1"]),
  ("conclusionOnly", conclusionOnly planted .document == ["r1"]),
  ("unanswered_document_ignores_proposal", unanswered withProposedReply .document == ["o1"]),
  ("unanswered_withProposals", unanswered withProposedReply .withProposals == []),
  ("circular_loops", circular loops .document == ["m", "n", "q"]),
  ("ungrounded_loops", ungrounded loops .document == [])
]

def all : IO (List (String × Bool)) := pure tests

end Test.FindingsTest
