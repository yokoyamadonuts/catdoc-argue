import CatdocArgue.Export

/-! `argueJson` end to end: one argument where every field of the report is non-empty somewhere. -/

namespace Test.ReportTest
open CatdocArgue

def document (loc : String) : String := "{\"kind\":\"document\",\"location\":\"" ++ loc ++ "\"}"
def proposed : String := "{\"kind\":\"proposed\",\"reason\":\"r\"}"

def claim (id role : String) (side : String := "proponent") : String :=
  "{\"id\":\"" ++ id ++ "\",\"text\":\"" ++ id ++ "\",\"role\":\"" ++ role ++ "\",\"side\":\"" ++
    side ++ "\",\"origin\":" ++ document "§1" ++ "}"

def support (id : String) (premises : List String) (conclusion origin : String) : String :=
  "{\"id\":\"" ++ id ++ "\",\"premises\":[" ++ ",".intercalate (premises.map fun p => "\"" ++ p ++ "\"") ++
    "],\"conclusion\":\"" ++ conclusion ++ "\",\"origin\":" ++ origin ++ "}"

/-- `c2` feeds only a proposal and `c7` only itself, so with `c5` they are unused in the document;
the only route to `c9` goes through `c4`, `c5` has no support in the document (a proposal gives one),
`c7` supports itself, `o3` is answered only by a proposal, `r2` attacks only the conclusion of `o4`,
and the proposal `s7` gives another route to `c9`. -/
def input : String :=
  "{\"claims\":[" ++ ",".intercalate [claim "c1" "premise", claim "c2" "premise", claim "c3" "premise",
    claim "c4" "intermediate", claim "c5" "intermediate", claim "c7" "intermediate",
    claim "c9" "conclusion", claim "x1" "intermediate" "opponent"] ++ "]," ++
  "\"supports\":[" ++ ",".intercalate [support "s1" ["c1"] "c4" (document "§2"),
    support "s2" ["c4", "c3"] "c9" (document "§3"), support "s3" ["c7"] "c7" (document "§4"),
    support "s7" ["c1"] "c9" proposed, support "s8" ["c2"] "c5" proposed] ++ "]," ++
  "\"objections\":[{\"id\":\"o3\",\"premises\":[\"x1\"],\"target\":{\"kind\":\"claim\",\"id\":\"c9\"}," ++
    "\"origin\":" ++ document "§5" ++ "}," ++
  "{\"id\":\"o4\",\"premises\":[\"x1\"],\"target\":{\"kind\":\"support\",\"id\":\"s2\"},\"origin\":" ++
    document "§6" ++ "}]," ++
  "\"replies\":[{\"id\":\"r2\",\"premises\":[\"c1\"],\"objection\":\"o4\",\"aim\":{\"kind\":\"conclusion\"}," ++
    "\"origin\":" ++ document "§7" ++ "}," ++
  "{\"id\":\"r9\",\"premises\":[\"c1\"],\"objection\":\"o3\",\"aim\":{\"kind\":\"link\"},\"origin\":" ++
    proposed ++ "}]}"

/-- 導出のない支えの結果。 -/
def unchecked (s : String) : String :=
  "{\"errors\":[],\"missingPremises\":[],\"status\":\"unchecked\",\"support\":\"" ++ s ++ "\"}"

def expected : String :=
  "{" ++
  "\"derivations\":[" ++ ",".intercalate (["s1", "s2", "s3", "s7", "s8"].map unchecked) ++ "]," ++
  "\"document\":{\"chokepoints\":[{\"claim\":\"c4\",\"conclusion\":\"c9\"}],\"circular\":[\"c7\"]," ++
  "\"conclusionOnlyReplies\":[\"r2\"],\"reached\":[\"c9\"]," ++
  "\"routes\":[{\"blockedBy\":[],\"conclusion\":\"c9\",\"reached\":true,\"singleRoute\":true}]," ++
  "\"unansweredObjections\":[\"o3\"]," ++
  "\"ungrounded\":[\"c5\"],\"unnecessaryPremises\":[],\"unusedClaims\":[\"c2\",\"c5\",\"c7\"]}," ++
  "\"errors\":[],\"schemeMatches\":[]," ++
  "\"withProposals\":{\"alternatives\":[{\"conclusion\":\"c9\",\"tree\":{\"from\":[{\"claim\":\"c1\"}]," ++
  "\"support\":\"s7\"}}],\"alternativesAtLimit\":false,\"circular\":[\"c7\"]," ++
  "\"conclusionOnlyReplies\":[\"r2\"],\"reached\":[\"c9\"],\"unansweredObjections\":[],\"ungrounded\":[]}}"

def dupInput : String :=
  "{\"claims\":[" ++ claim "c1" "premise" ++ "," ++ claim "c1" "premise" ++ "],\"supports\":[]}"

def tests : List (String × Bool) := [
  ("report_full", argueJson input == expected),
  ("report_errors", argueJson dupInput ==
    "{\"derivations\":null,\"document\":null,\"errors\":[\"Claim 'c1' is defined more than once\"],\"schemeMatches\":null,\"withProposals\":null}"),
  ("report_empty", argueJson "{\"claims\":[],\"supports\":[]}" ==
    "{\"derivations\":[],\"document\":{\"chokepoints\":[],\"circular\":[],\"conclusionOnlyReplies\":[],\"reached\":[]," ++
    "\"routes\":[],\"unansweredObjections\":[],\"ungrounded\":[],\"unnecessaryPremises\":[],\"unusedClaims\":[]},\"errors\":[],\"schemeMatches\":[]," ++
    "\"withProposals\":" ++
    "{\"alternatives\":[],\"alternativesAtLimit\":false,\"circular\":[],\"conclusionOnlyReplies\":[]," ++
    "\"reached\":[],\"unansweredObjections\":[],\"ungrounded\":[]}}"),
  ("report_decode_error", argueJson "{}" == "{\"error\":\"claims: missing field\"}"),
  ("runBytes_invalid_utf8",
    runBytes (ByteArray.mk #[0x7b, 0xff, 0x7d]) == "{\"error\":\"stdin is not valid UTF-8\"}")
]

def all : IO (List (String × Bool)) := pure tests

end Test.ReportTest
