import CatdocArgue.Verify.Findings
import Test.Build

/-! The structural findings on one argument with each gap planted on purpose. -/

namespace Test.FindingsTest
open CatdocArgue Test.Build

/-- `u` is ungrounded; `x` (objector) and `a` (supposition) must not be reported; `k1 → k2 → k1` is a cycle;
`o1` is unanswered, `o2` is conceded, `o3` is answered only by `r1`, which attacks its conclusion. -/
def planted : Argument :=
  mk [pc "p" .premise, pc "a" .supposition, pc "u" .intermediate, pc "x" .intermediate .objector,
      pc "k1" .intermediate, pc "k2" .intermediate, pc "c" .conclusion, pc "y" .premise .objector]
    [ps "s0" ["p", "u"] "c", ps "s1" ["k1"] "k2", ps "s2" ["k2"] "k1", ps "s3" ["a"] "c" ["a"]]
    [po "o1" ["y"] (.claim "c"), po "o2" ["y"] (.claim "u") true, po "o3" ["x"] (.support "s0")]
    [pr "r1" ["p"] "o3" .conclusion]

def withProposedReply : Argument :=
  { planted with replies := planted.replies ++ [qr "r9" ["p"] "o1" (.premise "y")] }

/-- A self-loop and a longer cycle through a claim reached from elsewhere. -/
def loops : Argument :=
  mk [pc "p" .premise, pc "m" .intermediate, pc "n" .intermediate, pc "q" .intermediate]
    [ps "s1" ["m", "p"] "m", ps "s2" ["p"] "n", ps "s3" ["n"] "q", ps "s4" ["q", "p"] "n"]

/-- `p3` feeds nothing that reaches `c`; every route to `c` goes through `m`. -/
def routes : Argument :=
  mk [pc "p1" .premise, pc "p2" .premise, pc "p3" .premise, pc "m" .intermediate,
      pc "p3x" .intermediate, pc "c" .conclusion]
    [ps "s1" ["p1"] "m", ps "s2" ["m", "p2"] "c", ps "s3" ["p3"] "p3x"]

def routesBypass : Argument := { routes with supports := routes.supports ++ [ps "s4" ["p2"] "c"] }

def tests : List (String × Bool) := [
  ("unnecessary", unnecessaryPremises routes == [("c", "p3")]),
  ("chokepoints", chokepoints routes == [("c", "m")]),
  ("unnecessary_bypass", unnecessaryPremises routesBypass == [("c", "p1"), ("c", "p3")]),
  ("chokepoints_bypass", chokepoints routesBypass == []),
  ("ungrounded", ungrounded planted .paper == ["u"]),
  ("circular", circular planted .paper == ["k1", "k2"]),
  ("unanswered", unanswered planted .paper == ["o1"]),
  ("conclusionOnly", conclusionOnly planted .paper == ["r1"]),
  ("unanswered_paper_ignores_proposal", unanswered withProposedReply .paper == ["o1"]),
  ("unanswered_withProposals", unanswered withProposedReply .withProposals == []),
  ("circular_loops", circular loops .paper == ["m", "n", "q"]),
  ("ungrounded_loops", ungrounded loops .paper == [])
]

def all : IO (List (String × Bool)) := pure tests

end Test.FindingsTest
