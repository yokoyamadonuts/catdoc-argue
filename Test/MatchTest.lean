import CatdocArgue
import Test.Build

/-! 論証の型との照らし合わせ:`matchErrors`、`missingRoles`、`missingArrows`、`proposedArrows` と報告。 -/

namespace Test.MatchTest
open CatdocArgue Test.Build

/-- 計画1の帰謬法の見本に、役割が中間の主張 `x` と、`a` を解消しない支え `s3`、提案の支え `s4` を足したもの。 -/
def arg (ms : List SchemeMatch) : Argument :=
  { mk [dc "p" .premise, dc "a" .supposition, dc "bot" .intermediate, dc "notA" .conclusion,
        dc "x" .intermediate]
      [ds "s1" ["a", "p"] "bot", ds "s2" ["bot"] "notA" ["a"], ds "s3" ["bot"] "notA",
       qs "s4" ["bot"] "notA" ["a"]] with schemeMatches := ms }

def deriveT : Tree := .node "s1" [.leaf "a", .leaf "p"]
def concludeT : Tree := .node "s2" [.leaf "bot"]

def m (id : String) (roles : List (String × String)) (arrows : List (String × Tree))
    (scheme : String := "reductio") : SchemeMatch :=
  { id, scheme, roles, arrows }

def full (id : String := "m1") : SchemeMatch :=
  m id [("assumption", "a"), ("contradiction", "bot"), ("negation", "notA")]
    [("conclude", concludeT), ("derive", deriveT)]

/-- 仮定を明示しない帰謬法:`assumption` と `derive` を対応させない。 -/
def implicitAssumption : SchemeMatch :=
  m "m1" [("contradiction", "bot"), ("negation", "notA")] [("conclude", concludeT)]

def reductio : Scheme := CatdocArgue.reductio

def resultOf (ms : List SchemeMatch) : Option (List MatchResult) := (argue (arg ms)).schemeMatches

def summary (r : MatchResult) : String × List String × List String × List String × List String :=
  (r.id, r.errors.map (·.message), r.missingRoles, r.missingArrows, r.proposedArrows)

def tests : List (String × Bool) := [
  ("full_ok", matchErrors (arg []) (full) == [] && missingRoles reductio full == [] &&
    missingArrows reductio full == []),
  ("implicit_assumption", matchErrors (arg []) implicitAssumption == [] &&
    missingRoles reductio implicitAssumption == ["assumption"] &&
    missingArrows reductio implicitAssumption == ["derive"]),
  ("unknown_role", matchErrors (arg [])
      (m "m1" [("assumption", "a"), ("contradiction", "bot"), ("negation", "notA"), ("premise9", "p")] []) ==
    [.unknownRole "m1" "reductio" "premise9"]),
  ("unknown_scheme_next_to_valid",
    (resultOf [m "m0" [("x", "p")] [] (scheme := "syllogism"), full]).map (·.map summary) ==
      some [("m0", ["Match 'm0' refers to unknown scheme 'syllogism'"], [], [], []),
            ("m1", [], [], [], [])]),
  ("ill_formed_no_matches",
    (argue { arg [full] with supports := [ds "s1" [] "bot"] }).schemeMatches.isNone),
  ("two_matches", (resultOf [full "m1", { implicitAssumption with id := "m2" }]).map (·.map summary) ==
    some [("m1", [], [], [], []), ("m2", [], ["assumption"], ["derive"], [])]),
  ("duplicate_match_id", (wellFormedErrors (arg [full "m1", full "m1"])).map (·.message) ==
    ["Match 'm1' is defined more than once"]),
  ("role_wrong_kind", matchErrors (arg []) (m "m1" [("assumption", "x")] []) ==
    [.roleWrongKind "m1" "assumption" "x" .supposition]),
  ("role_undefined_claim", matchErrors (arg []) (m "m1" [("negation", "zz")] []) ==
    [.roleUndefinedClaim "m1" "negation" "zz"]),
  ("unknown_arrow", matchErrors (arg []) (m "m1" [] [("refute", .leaf "p")]) ==
    [.unknownArrow "m1" "reductio" "refute"]),
  ("arrow_role_unmapped", matchErrors (arg []) (m "m1" [("contradiction", "bot")] [("conclude", concludeT)]) ==
    [.arrowRoleUnmapped "m1" "conclude" "negation"]),
  ("missing_discharge", matchErrors (arg [])
      (m "m1" [("assumption", "a"), ("contradiction", "bot"), ("negation", "notA")]
        [("conclude", .node "s3" [.leaf "bot"])]) ==
    [.arrowMissingDischarge "m1" "conclude" "a"]),
  ("arrow_image_error", matchErrors (arg [])
      (m "m1" [("assumption", "a"), ("contradiction", "notA")] [("derive", deriveT)]) ==
    [.arrowImage "m1" "derive" (.wrongRoot "bot" "notA")]),
  ("proposed_arrow", proposedArrows (arg [])
      (m "m1" [("assumption", "a"), ("contradiction", "bot"), ("negation", "notA")]
        [("conclude", .node "s4" [.leaf "bot"]), ("derive", deriveT)]) == ["conclude"])
]

def all : IO (List (String × Bool)) := pure tests

end Test.MatchTest
