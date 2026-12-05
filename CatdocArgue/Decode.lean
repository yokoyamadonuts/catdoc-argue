import CatdocArgue.Json
import CatdocArgue.Data

/-! Decoding the input JSON into `Argument`, in the style of catdoc-verified `Decode.lean`.
Errors name the path of the offending field, e.g. `claims[0].role: expected one of premise, conclusion,
intermediate, supposition` or `supports: missing field`. Paths have no `$.` prefix; only the root itself
is named `$` (`$: expected object`).

Optional fields (`discharges`, `conceded`, `speaker`, `formula`, `objections`, `replies`, `limit`,
`schemeMatches`, and `roles` / `arrows` of a match) take their default (`[]`, `false`, none, none, `[]`, `[]`, `20`,
`[]`, `{}`, `{}`) when absent or JSON `null`. A tree is at most 1000 levels deep. `limit` must be an integer from 1 to 100
written without a fraction or an exponent. Unknown keys are ignored. -/

namespace CatdocArgue
namespace Decode

abbrev D (α : Type) := Except String α

private def fail {α} (path : String) (msg : String) : D α := .error s!"{path}: {msg}"

private def field? (fs : Array (String × Json)) (k : String) : Option Json :=
  (fs.find? (·.1 == k)).map (·.2)

/-- An optional field: absent and `null` both mean "use the default". -/
private def optField? (fs : Array (String × Json)) (k : String) : Option Json :=
  match field? fs k with
  | some .null => none
  | j => j

private def child (path k : String) : String :=
  if path.isEmpty then k else s!"{path}.{k}"

private def asObj (path : String) : Json → D (Array (String × Json))
  | .obj fs => .ok fs
  | _ => fail path "expected object"

private def asArr (path : String) : Json → D (Array Json)
  | .arr xs => .ok xs
  | _ => fail path "expected array"

private def asStr (path : String) : Json → D String
  | .str s => .ok s
  | _ => fail path "expected string"

private def asBool (path : String) : Json → D Bool
  | .bool b => .ok b
  | _ => fail path "expected boolean"

private def req (fs : Array (String × Json)) (path k : String) : D Json :=
  match field? fs k with
  | some j => .ok j
  | none => fail (child path k) "missing field"

private def reqStr (fs : Array (String × Json)) (path k : String) : D String := do
  asStr (child path k) (← req fs path k)

private def mapIdx {α} (path : String) (f : String → Json → D α) (xs : List Json) : D (List α) :=
  let rec go (i : Nat) : List Json → D (List α)
    | [] => .ok []
    | x :: rest => do
      let a ← f s!"{path}[{i}]" x
      let as ← go (i + 1) rest
      pure (a :: as)
  go 0 xs

private def reqList {α} (fs : Array (String × Json)) (path k : String)
    (f : String → Json → D α) : D (List α) := do
  let xs ← asArr (child path k) (← req fs path k)
  mapIdx (child path k) f xs.toList

private def optList {α} (fs : Array (String × Json)) (path k : String)
    (f : String → Json → D α) : D (List α) :=
  match optField? fs k with
  | none => .ok []
  | some j => do
    let xs ← asArr (child path k) j
    mapIdx (child path k) f xs.toList

private def idList (fs : Array (String × Json)) (path k : String) : D (List String) :=
  reqList fs path k asStr

private def role (path : String) (j : Json) : D Role := do
  match ← asStr path j with
  | "premise" => pure .premise
  | "conclusion" => pure .conclusion
  | "intermediate" => pure .intermediate
  | "supposition" => pure .supposition
  | _ => fail path "expected one of premise, conclusion, intermediate, supposition"

private def side (path : String) (j : Json) : D Side := do
  match ← asStr path j with
  | "proponent" => pure .proponent
  | "opponent" => pure .opponent
  | _ => fail path "expected one of proponent, opponent"

private def origin (path : String) (j : Json) : D Origin := do
  let fs ← asObj path j
  match ← reqStr fs path "kind" with
  | "document" => pure (.document (← reqStr fs path "location"))
  | "proposed" => pure (.proposed (← reqStr fs path "reason"))
  | _ => fail (child path "kind") "expected one of document, proposed"

private def target (path : String) (j : Json) : D Target := do
  let fs ← asObj path j
  match ← reqStr fs path "kind" with
  | "claim" => pure (.claim (← reqStr fs path "id"))
  | "support" => pure (.support (← reqStr fs path "id"))
  | _ => fail (child path "kind") "expected one of claim, support"

private def aim (path : String) (j : Json) : D Aim := do
  let fs ← asObj path j
  match ← reqStr fs path "kind" with
  | "premise" => pure (.premise (← reqStr fs path "claim"))
  | "link" => pure .link
  | "conclusion" => pure .conclusion
  | _ => fail (child path "kind") "expected one of premise, link, conclusion"

private def claim (path : String) (j : Json) : D Claim := do
  let fs ← asObj path j
  let formula ← match optField? fs "formula" with
    | none => pure none
    | some f => some <$> asStr (child path "formula") f
  let speaker ← match optField? fs "speaker" with
    | none => pure none
    | some f => some <$> asStr (child path "speaker") f
  pure { id := ← reqStr fs path "id", text := ← reqStr fs path "text",
         role := ← role (child path "role") (← req fs path "role"),
         side := ← side (child path "side") (← req fs path "side"),
         speaker, origin := ← origin (child path "origin") (← req fs path "origin"), formula }

private def support (path : String) (j : Json) : D Support := do
  let fs ← asObj path j
  pure { id := ← reqStr fs path "id", premises := ← idList fs path "premises",
         conclusion := ← reqStr fs path "conclusion",
         discharges := ← optList fs path "discharges" asStr,
         origin := ← origin (child path "origin") (← req fs path "origin") }

private def objection (path : String) (j : Json) : D Objection := do
  let fs ← asObj path j
  let conceded ← match optField? fs "conceded" with
    | none => pure false
    | some b => asBool (child path "conceded") b
  pure { id := ← reqStr fs path "id", premises := ← idList fs path "premises",
         target := ← target (child path "target") (← req fs path "target"), conceded,
         origin := ← origin (child path "origin") (← req fs path "origin") }

private def reply (path : String) (j : Json) : D Reply := do
  let fs ← asObj path j
  pure { id := ← reqStr fs path "id", premises := ← idList fs path "premises",
         objection := ← reqStr fs path "objection",
         aim := ← aim (child path "aim") (← req fs path "aim"),
         origin := ← origin (child path "origin") (← req fs path "origin") }

/-- `limit`: an integer literal from 1 to 100 (no sign, fraction or exponent). -/
private def limit (fs : Array (String × Json)) : D Nat :=
  match optField? fs "limit" with
  | none => .ok 20
  | some (.num l) =>
    match l.toNat? with
    | some n => if 1 ≤ n ∧ n ≤ 100 then .ok n else fail "limit" "expected an integer from 1 to 100"
    | none => fail "limit" "expected an integer from 1 to 100"
  | some _ => fail "limit" "expected an integer from 1 to 100"

/-- 支えの木:葉 `{"claim":"<id>"}`、節 `{"from":[<木>,...],"support":"<id>"}`。`support` があれば節。
深さは `fuel`(1000)まで。 -/
def tree : Nat → String → Json → D Tree
  | 0, path, _ => fail path "tree is deeper than 1000"
  | n + 1, path, j => do
    let fs ← asObj path j
    match optField? fs "support" with
    | some sj =>
      let sid ← asStr (child path "support") sj
      let kids ← reqList fs path "from" (tree n)
      pure (.node sid kids)
    | none => pure (.leaf (← reqStr fs path "claim"))

/-- オブジェクトの各値を `f` で読む(キーの辞書順)。 -/
private def objFields {α} (path : String) (f : String → Json → D α) (j : Json) : D (List (String × α)) := do
  let fs ← asObj path j
  let rec go : List (String × Json) → D (List (String × α))
    | [] => .ok []
    | (k, v) :: rest => do
      let x ← f (child path k) v
      let xs ← go rest
      pure ((k, x) :: xs)
  go fs.toList

private def optObj {α} (fs : Array (String × Json)) (path k : String) (f : String → Json → D α) :
    D (List (String × α)) :=
  match optField? fs k with
  | none => .ok []
  | some j => objFields (child path k) f j

private def schemeMatch (path : String) (j : Json) : D SchemeMatch := do
  let fs ← asObj path j
  pure { id := ← reqStr fs path "id", scheme := ← reqStr fs path "scheme",
         roles := ← optObj fs path "roles" asStr,
         arrows := ← optObj fs path "arrows" (tree 1000) }

def argument (j : Json) : D Argument := do
  let fs ← asObj "$" j
  pure { claims := ← reqList fs "" "claims" claim,
         supports := ← reqList fs "" "supports" support,
         objections := ← optList fs "" "objections" objection,
         replies := ← optList fs "" "replies" reply,
         limit := ← limit fs,
         schemeMatches := ← optList fs "" "schemeMatches" schemeMatch }

end Decode

def decodeArgument (s : String) : Except String Argument :=
  match Json.parse s with
  | .error e => .error s!"invalid JSON: {e}"
  | .ok j => Decode.argument j

/-- 入力が求めること:論証の検査か、型の一覧か。 -/
inductive Request
  | check (a : Argument)
  | schemes

namespace Decode

/-- `{"request":"schemes"}` なら型の一覧。ほかのキーは読まない。`request` がない(か `null`)なら論証。 -/
def request (j : Json) : D Request :=
  match j with
  | .obj fs =>
    match optField? fs "request" with
    | none => .check <$> argument j
    | some (.str "schemes") => .ok .schemes
    | some _ => fail "request" "expected schemes"
  | _ => .check <$> argument j

end Decode

def decodeRequest (s : String) : Except String Request :=
  match Json.parse s with
  | .error e => .error s!"invalid JSON: {e}"
  | .ok j => Decode.request j

end CatdocArgue
