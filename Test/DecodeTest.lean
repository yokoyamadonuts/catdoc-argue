import CatdocArgue.Decode

/-! `decodeArgument`: defaults of the optional fields, and the paths named in errors. -/

namespace Test.DecodeTest
open CatdocArgue

/-- The input example of the plan, with every optional field left out. -/
def minimalInput : String :=
  "{\"claims\":[{\"id\":\"c1\",\"text\":\"t\",\"role\":\"premise\",\"speaker\":\"author\"," ++
  "\"origin\":{\"kind\":\"paper\",\"location\":\"§2 ¶3\"}}," ++
  "{\"id\":\"c2\",\"text\":\"u\",\"role\":\"conclusion\",\"speaker\":\"author\"," ++
  "\"origin\":{\"kind\":\"proposed\",\"reason\":\"r\"},\"extra\":1}]," ++
  "\"supports\":[{\"id\":\"s1\",\"premises\":[\"c1\"],\"conclusion\":\"c2\"," ++
  "\"origin\":{\"kind\":\"paper\",\"location\":\"§3\"}}]}"

def minimalExpected : Argument where
  claims := [
    { id := "c1", text := "t", role := .premise, speaker := .author, origin := .paper "§2 ¶3",
      formula := none },
    { id := "c2", text := "u", role := .conclusion, speaker := .author, origin := .proposed "r",
      formula := none }]
  supports := [{ id := "s1", premises := ["c1"], conclusion := "c2", discharges := [],
                 origin := .paper "§3" }]
  objections := []
  replies := []
  limit := 20

def fullInput : String :=
  "{\"claims\":[{\"id\":\"c1\",\"text\":\"t\",\"role\":\"supposition\",\"speaker\":\"objector\"," ++
  "\"origin\":{\"kind\":\"paper\",\"location\":\"§1\"},\"formula\":\"(box p)\"}]," ++
  "\"supports\":[{\"id\":\"s1\",\"premises\":[\"c1\"],\"conclusion\":\"c1\",\"discharges\":[\"c1\"]," ++
  "\"origin\":{\"kind\":\"paper\",\"location\":\"§3\"}}]," ++
  "\"objections\":[{\"id\":\"o1\",\"premises\":[\"c1\"],\"target\":{\"kind\":\"support\",\"id\":\"s1\"}," ++
  "\"conceded\":true,\"origin\":{\"kind\":\"paper\",\"location\":\"§4\"}}]," ++
  "\"replies\":[{\"id\":\"r1\",\"premises\":[],\"objection\":\"o1\",\"aim\":{\"kind\":\"premise\",\"claim\":\"c1\"}," ++
  "\"origin\":{\"kind\":\"proposed\",\"reason\":\"x\"}}],\"limit\":100}"

def fullExpected : Argument where
  claims := [{ id := "c1", text := "t", role := .supposition, speaker := .objector,
               origin := .paper "§1", formula := some "(box p)" }]
  supports := [{ id := "s1", premises := ["c1"], conclusion := "c1", discharges := ["c1"],
                 origin := .paper "§3" }]
  objections := [{ id := "o1", premises := ["c1"], target := .support "s1", conceded := true,
                   origin := .paper "§4" }]
  replies := [{ id := "r1", premises := [], objection := "o1", aim := .premise "c1",
                origin := .proposed "x" }]
  limit := 100

def isOk (r : Except String Argument) (a : Argument) : Bool :=
  match r with | .ok b => decide (b = a) | .error _ => false

def errContains (r : Except String Argument) (needle : String) : Bool :=
  match r with
  | .error e => (e.splitOn needle).length > 1
  | .ok _ => false

def isErr {α} (r : Except String α) : Bool :=
  match r with | .error _ => true | .ok _ => false

/-- `minimalInput` with `s` spliced in before the closing brace. -/
def withTop (s : String) : String := String.ofList (minimalInput.toList.dropLast) ++ s ++ "}"

def oneClaim (fields : String) : String :=
  "{\"claims\":[{\"id\":\"c1\",\"text\":\"t\",\"speaker\":\"author\"," ++ fields ++ "}],\"supports\":[]}"

def oneReply (aim : String) : String :=
  "{\"claims\":[],\"supports\":[],\"replies\":[{\"id\":\"r1\",\"premises\":[],\"objection\":\"o1\"," ++
  "\"aim\":" ++ aim ++ ",\"origin\":{\"kind\":\"paper\",\"location\":\"§1\"}}]}"

def limitOf (r : Except String Argument) : Option Nat :=
  match r with | .ok a => some a.limit | .error _ => none

def tests : List (String × Bool) := [
  ("decode_minimal_defaults", isOk (decodeArgument minimalInput) minimalExpected),
  ("decode_full", isOk (decodeArgument fullInput) fullExpected),
  ("decode_bad_role", errContains (decodeArgument
      (oneClaim "\"role\":\"axiom\",\"origin\":{\"kind\":\"paper\",\"location\":\"§1\"}")) "claims[0].role"),
  ("decode_limit_0", isErr (decodeArgument (withTop ",\"limit\":0"))),
  ("decode_limit_101", isErr (decodeArgument (withTop ",\"limit\":101"))),
  ("decode_limit_fraction", isErr (decodeArgument (withTop ",\"limit\":1.5"))),
  ("decode_limit_100", limitOf (decodeArgument (withTop ",\"limit\":100")) == some 100),
  ("decode_paper_without_location", isErr (decodeArgument
      (oneClaim "\"role\":\"premise\",\"origin\":{\"kind\":\"paper\"}"))),
  ("decode_aim_premise_without_claim", isErr (decodeArgument (oneReply "{\"kind\":\"premise\"}"))),
  ("decode_aim_link", isOk (decodeArgument (oneReply "{\"kind\":\"link\"}"))
      { claims := [], supports := [], objections := [], limit := 20,
        replies := [{ id := "r1", premises := [], objection := "o1", aim := .link, origin := .paper "§1" }] }),
  ("decode_missing_supports", match decodeArgument "{\"claims\":[]}" with
      | .error e => e == "supports: missing field" | .ok _ => false),
  ("decode_root", match decodeArgument "[]" with
      | .error e => e == "$: expected object" | .ok _ => false),
  ("decode_broken", isErr (decodeArgument "{\"claims\":"))
]

def all : IO (List (String × Bool)) := pure tests

end Test.DecodeTest
