import CatdocArgue.Verify.WellFormed
import Test.Build

/-! `wellFormedErrors` on hand-written arguments; expected messages are written by hand. -/

namespace Test.WellFormedTest
open CatdocArgue Test.Build

def good : Argument :=
  mk [pc "p" .premise, pc "a" .supposition, pc "bot" .intermediate, pc "c" .conclusion,
      pc "x" .premise .objector, pc "y" .premise]
    [ps "s1" ["a", "p"] "bot", ps "s2" ["bot"] "c" ["a"]]
    [po "o1" ["x"] (.claim "c")]
    [pr "r1" ["y"] "o1" (.premise "x")]

def suppositions (n : Nat) : List Claim :=
  (List.range n).map fun i => pc s!"a{i}" .supposition

def cases : List (String × Argument × List String) := [
  ("good", good, []),
  ("dupClaim", mk [pc "c1" .premise, pc "c1" .premise, pc "c1" .conclusion] [],
    ["Claim 'c1' is defined more than once"]),
  ("dupAcrossKinds", mk [pc "s1" .premise, pc "c" .conclusion] [ps "s1" ["s1"] "c"], []),
  ("dupSupportObjectionReply",
    mk [pc "p" .premise, pc "c" .conclusion] [ps "s" ["p"] "c", ps "s" ["p"] "c"]
      [po "o" ["p"] (.claim "c"), po "o" ["p"] (.claim "c")]
      [pr "r" [] "o" .link, pr "r" [] "o" .link],
    ["Support 's' is defined more than once", "Objection 'o' is defined more than once",
     "Reply 'r' is defined more than once"]),
  ("undefinedRefs",
    mk [pc "p" .premise] [ps "s1" ["p", "q"] "c" ["z"]]
      [po "o1" ["w"] (.support "s9")] [pr "r1" ["v"] "o9" (.premise "u")],
    ["'s1' refers to undefined claim 'q'", "'s1' refers to undefined claim 'c'",
     "'s1' refers to undefined claim 'z'", "'o1' refers to undefined claim 'w'",
     "'o1' refers to undefined support 's9'", "'r1' refers to undefined claim 'v'",
     "'r1' refers to undefined claim 'u'", "'r1' refers to undefined objection 'o9'"]),
  ("emptyLocation",
    mk [{ pc "p" .premise with origin := .paper "" }, pc "c" .conclusion]
      [{ ps "s1" ["p"] "c" with origin := .paper "" }],
    ["'p' comes from the paper but has an empty location",
     "'s1' comes from the paper but has an empty location"]),
  ("paperUsesProposal", mk [qc "p1" .premise, pc "c" .conclusion] [ps "s1" ["p1"] "c"],
    ["'s1' comes from the paper but refers to the proposal 'p1'"]),
  ("paperObjectionAttacksProposal",
    mk [pc "p" .premise, qc "c" .conclusion, pc "x" .premise .objector] [qs "s9" ["p"] "c"]
      [po "o1" ["x"] (.support "s9")],
    ["'o1' comes from the paper but refers to the proposal 's9'"]),
  ("proposalUsesPaper", mk [pc "p" .premise, qc "c" .conclusion] [qs "s1" ["p"] "c"], []),
  ("noPremises", mk [pc "c" .conclusion] [ps "s1" [] "c"], ["Support 's1' has no premises"]),
  ("dischargesNonSupposition", mk [pc "p" .premise, pc "c" .conclusion] [ps "s1" ["p"] "c" ["p"]],
    ["Support 's1' discharges 'p', which is not a supposition"]),
  ("aimNotObjectionPremise",
    mk [pc "p" .premise, pc "c" .conclusion, pc "x" .premise .objector] [ps "s1" ["p"] "c"]
      [po "o1" ["x"] (.claim "c")] [pr "r1" [] "o1" (.premise "p")],
    ["Reply 'r1' aims at 'p', which is not a premise of its objection"]),
  ("sixteenSuppositions", mk (suppositions 16) [], []),
  ("seventeenSuppositions", mk (suppositions 17) [],
    ["The argument has 17 suppositions; at most 16 are supported"])
]

def tests : List (String × Bool) :=
  cases.map fun (n, a, msgs) => (s!"wellFormed_{n}", (wellFormedErrors a).map (·.message) == msgs)

def all : IO (List (String × Bool)) := pure tests

end Test.WellFormedTest
