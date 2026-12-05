import CatdocArgue.Verify.WellFormed
import Test.Build

/-! `wellFormedErrors` on hand-written arguments; expected messages are written by hand. -/

namespace Test.WellFormedTest
open CatdocArgue Test.Build

def good : Argument :=
  mk [dc "p" .premise, dc "a" .supposition, dc "bot" .intermediate, dc "c" .conclusion,
      dc "x" .premise .opponent, dc "y" .premise]
    [ds "s1" ["a", "p"] "bot", ds "s2" ["bot"] "c" ["a"]]
    [dobj "o1" ["x"] (.claim "c")]
    [drep "r1" ["y"] "o1" (.premise "x")]

def suppositions (n : Nat) : List Claim :=
  (List.range n).map fun i => dc s!"a{i}" .supposition

def cases : List (String × Argument × List String) := [
  ("good", good, []),
  ("dupClaim", mk [dc "c1" .premise, dc "c1" .premise, dc "c1" .conclusion] [],
    ["Claim 'c1' is defined more than once"]),
  ("dupAcrossKinds", mk [dc "s1" .premise, dc "c" .conclusion] [ds "s1" ["s1"] "c"], []),
  ("dupSupportObjectionReply",
    mk [dc "p" .premise, dc "c" .conclusion] [ds "s" ["p"] "c", ds "s" ["p"] "c"]
      [dobj "o" ["p"] (.claim "c"), dobj "o" ["p"] (.claim "c")]
      [drep "r" [] "o" .link, drep "r" [] "o" .link],
    ["Support 's' is defined more than once", "Objection 'o' is defined more than once",
     "Reply 'r' is defined more than once"]),
  ("undefinedRefs",
    mk [dc "p" .premise] [ds "s1" ["p", "q"] "c" ["z"]]
      [dobj "o1" ["w"] (.support "s9")] [drep "r1" ["v"] "o9" (.premise "u")],
    ["'s1' refers to undefined claim 'q'", "'s1' refers to undefined claim 'c'",
     "'s1' refers to undefined claim 'z'", "'o1' refers to undefined claim 'w'",
     "'o1' refers to undefined support 's9'", "'r1' refers to undefined claim 'v'",
     "'r1' refers to undefined claim 'u'", "'r1' refers to undefined objection 'o9'"]),
  ("emptyLocation",
    mk [{ dc "p" .premise with origin := .document "" }, dc "c" .conclusion]
      [{ ds "s1" ["p"] "c" with origin := .document "" }],
    ["'p' comes from the document but has an empty location",
     "'s1' comes from the document but has an empty location"]),
  ("documentUsesProposal", mk [qc "p1" .premise, dc "c" .conclusion] [ds "s1" ["p1"] "c"],
    ["'s1' comes from the document but refers to the proposal 'p1'"]),
  ("documentObjectionAttacksProposal",
    mk [dc "p" .premise, qc "c" .conclusion, dc "x" .premise .opponent] [qs "s9" ["p"] "c"]
      [dobj "o1" ["x"] (.support "s9")],
    ["'o1' comes from the document but refers to the proposal 's9'"]),
  ("proposalUsesDocument", mk [dc "p" .premise, qc "c" .conclusion] [qs "s1" ["p"] "c"], []),
  ("noPremises", mk [dc "c" .conclusion] [ds "s1" [] "c"], ["Support 's1' has no premises"]),
  ("dischargesNonSupposition", mk [dc "p" .premise, dc "c" .conclusion] [ds "s1" ["p"] "c" ["p"]],
    ["Support 's1' discharges 'p', which is not a supposition"]),
  ("aimNotObjectionPremise",
    mk [dc "p" .premise, dc "c" .conclusion, dc "x" .premise .opponent] [ds "s1" ["p"] "c"]
      [dobj "o1" ["x"] (.claim "c")] [drep "r1" [] "o1" (.premise "p")],
    ["Reply 'r1' aims at 'p', which is not a premise of its objection"]),
  ("sixteenSuppositions", mk (suppositions 16) [], []),
  ("seventeenSuppositions", mk (suppositions 17) [],
    ["The argument has 17 suppositions; at most 16 are supported"])
]

def tests : List (String × Bool) :=
  cases.map fun (n, a, msgs) => (s!"wellFormed_{n}", (wellFormedErrors a).map (·.message) == msgs)

def all : IO (List (String × Bool)) := pure tests

end Test.WellFormedTest
