import CatdocArgue.Error
import CatdocArgue.Modal.Support

/-! `AError.message` for every constructor, and the message table of the README. -/

namespace Test.ErrorTest
open CatdocArgue

def cases : List (AError × String) := [
  (.duplicateId "Claim" "c1", "Claim 'c1' is defined more than once"),
  (.undefinedClaim "s1" "c9", "'s1' refers to undefined claim 'c9'"),
  (.undefinedSupport "o1" "s9", "'o1' refers to undefined support 's9'"),
  (.undefinedObjection "r1" "o9", "'r1' refers to undefined objection 'o9'"),
  (.missingLocation "c1", "'c1' comes from the document but has an empty location"),
  (.documentRefersToProposal "s1" "p1", "'s1' comes from the document but refers to the proposal 'p1'"),
  (.noPremises "s1", "Support 's1' has no premises"),
  (.dischargesNonSupposition "s1" "c1", "Support 's1' discharges 'c1', which is not a supposition"),
  (.aimNotObjectionPremise "r1" "c1", "Reply 'r1' aims at 'c1', which is not a premise of its objection"),
  (.tooManySuppositions 17, "The argument has 17 suppositions; at most 16 are supported")
]

def tests : List (String × Bool) :=
  cases.map fun (e, s) => (s!"message: {s}", e.message == s)

/-! ## 文言の表(README の「誤りの文言」)

各構成子に、引数の名前を `{…}` で囲んだ文字列を渡し、`message` の結果を文言の型紙にする。
`tooManySuppositions` の引数は数なので、`17` を渡し、文言の `17` を `{n}` に置き換える。 -/

/-- (構成子と引数の名前, 引数の名前を入れた誤り, 文言の中で置き換える組)。`Error.lean` の順に。 -/
def templates : List (String × AError × List (String × String)) := [
  ("duplicateId k i", .duplicateId "{k}" "{i}", []),
  ("undefinedClaim o i", .undefinedClaim "{o}" "{i}", []),
  ("undefinedSupport o i", .undefinedSupport "{o}" "{i}", []),
  ("undefinedObjection o i", .undefinedObjection "{o}" "{i}", []),
  ("missingLocation i", .missingLocation "{i}", []),
  ("documentRefersToProposal o i", .documentRefersToProposal "{o}" "{i}", []),
  ("noPremises s", .noPremises "{s}", []),
  ("dischargesNonSupposition s c", .dischargesNonSupposition "{s}" "{c}", []),
  ("aimNotObjectionPremise r c", .aimNotObjectionPremise "{r}" "{c}", []),
  ("tooManySuppositions n", .tooManySuppositions 17, [("17", "{n}")])
]

/-- `templates` は `AError` のすべての構成子を含む。構成子を足して `templates` に足し忘れると、
ここが証明できずに `lake test` で落ちる。 -/
theorem templates_cover (e : AError) : e.ctorIdx ∈ templates.map (·.2.1.ctorIdx) := by
  cases e <;> simp [templates, AError.ctorIdx]

def tableRow (sig : String) (e : AError) (subst : List (String × String)) : String :=
  let msg := subst.foldl (fun m (x, y) => m.replace x y) e.message
  s!"| `{sig}` | `{msg}` |"

/-- README.md の `<!-- messages:begin -->` と `<!-- messages:end -->` の間の、`| \`` で始まる行が、
`templates` から作った行と、順まで含めてちょうど一致する。 -/
def readmeTable : IO (List (String × Bool)) := do
  let text ← IO.FS.readFile "README.md"
  let ls := text.splitOn "\n"
  let afterBegin := (ls.dropWhile (· != "<!-- messages:begin -->")).drop 1
  let block := afterBegin.takeWhile (· != "<!-- messages:end -->")
  let rows := block.filter (·.startsWith "| `")
  let expected := templates.map fun (sig, e, subst) => tableRow sig e subst
  let missing := expected.filter (!rows.contains ·)
  let extra := rows.filter (!expected.contains ·)
  for r in missing do IO.println s!"  README lacks: {r}"
  for r in extra do IO.println s!"  README has an unexpected row: {r}"
  return [("readme_message_table", !afterBegin.isEmpty && rows == expected)]

/-! ## 型との照らし合わせの誤りの文言(README の「型との照らし合わせの誤りの文言」) -/

/-- (構成子と引数の名前, 引数の名前を入れた誤り)。`Error.lean` の順に。`roleWrongKind` の `{k}` は
`supposition` を渡し、文言の `supposition` を `{k}` に置き換える。 -/
def matchTemplates : List (String × MError × List (String × String)) := [
  ("unknownScheme m s", .unknownScheme "{m}" "{s}", []),
  ("unknownRole m s r", .unknownRole "{m}" "{s}" "{r}", []),
  ("unknownArrow m s f", .unknownArrow "{m}" "{s}" "{f}", []),
  ("roleUndefinedClaim m r c", .roleUndefinedClaim "{m}" "{r}" "{c}", []),
  ("roleWrongKind m r c k", .roleWrongKind "{m}" "{r}" "{c}" .supposition, [("supposition", "{k}")]),
  ("arrowRoleUnmapped m f r", .arrowRoleUnmapped "{m}" "{f}" "{r}", []),
  ("arrowImage m f (undefinedSupport s)", .arrowImage "{m}" "{f}" (.undefinedSupport "{s}"), []),
  ("arrowImage m f (wrongChildren s)", .arrowImage "{m}" "{f}" (.wrongChildren "{s}"), []),
  ("arrowImage m f (wrongRoot g e)", .arrowImage "{m}" "{f}" (.wrongRoot "{g}" "{e}"), []),
  ("arrowImage m f (badLeaf c)", .arrowImage "{m}" "{f}" (.badLeaf "{c}"), []),
  ("arrowImage m f (openSupposition c)", .arrowImage "{m}" "{f}" (.openSupposition "{c}"), []),
  ("arrowImage m f (missingInput c)", .arrowImage "{m}" "{f}" (.missingInput "{c}"), []),
  ("arrowMissingDischarge m f c", .arrowMissingDischarge "{m}" "{f}" "{c}", [])
]

/-- `matchTemplates` は `MError` のすべての構成子を含む。 -/
theorem matchTemplates_cover (e : MError) : e.ctorIdx ∈ matchTemplates.map (·.2.1.ctorIdx) := by
  cases e <;> simp [matchTemplates, MError.ctorIdx]

/-- `arrowImage` の行は `ImageError` のすべての構成子を含む。 -/
theorem matchTemplates_cover_image (e : ImageError) :
    e.ctorIdx ∈ matchTemplates.filterMap fun t =>
      match t.2.1 with | .arrowImage _ _ ie => some ie.ctorIdx | _ => none := by
  cases e <;> simp [matchTemplates, ImageError.ctorIdx]

def matchTests : List (String × Bool) := [
  ("match_message_wrong_kind", (MError.roleWrongKind "m1" "assumption" "x" .supposition).message ==
    "Match 'm1' maps role 'assumption' to 'x', which is not a supposition")
]

/-- `begin` と `end` の印の間の、`| \`` で始まる行が、型紙から作った行と、順まで含めてちょうど一致する。 -/
def checkTable (name begin «end» : String) (expected : List String) : IO (List (String × Bool)) := do
  let text ← IO.FS.readFile "README.md"
  let ls := text.splitOn "\n"
  let afterBegin := (ls.dropWhile (· != begin)).drop 1
  let block := afterBegin.takeWhile (· != «end»)
  let rows := block.filter (·.startsWith "| `")
  for r in expected.filter (!rows.contains ·) do IO.println s!"  README lacks: {r}"
  for r in rows.filter (!expected.contains ·) do IO.println s!"  README has an unexpected row: {r}"
  return [(name, !afterBegin.isEmpty && rows == expected)]

def matchReadmeTable : IO (List (String × Bool)) :=
  checkTable "readme_match_message_table" "<!-- match-messages:begin -->" "<!-- match-messages:end -->"
    (matchTemplates.map fun (sig, e, subst) =>
      let msg := subst.foldl (fun m (x, y) => m.replace x y) e.message
      s!"| `{sig}` | `{msg}` |")

/-! ## 導出の検査の文言(README の「導出の検査の文言」) -/

/-- 規則の引数には `hyp`、体系には `K` を渡し、文言の中で `{r}`、`{s}` に置き換える。 -/
def ruleSubst : List (String × String) := [("(hyp)", "({r})"), ("'hyp'", "'{r}'"), ("in K", "in {s}")]

def derivationTemplates : List (String × Modal.DError) := [
  ("ruleNotInSystem p r s", .ruleNotInSystem "{p}" .hyp .K),
  ("badShape p r", .badShape "{p}" .hyp),
  ("wrongConclusion p r", .wrongConclusion "{p}" .hyp),
  ("notFresh p r x", .notFresh "{p}" .hyp "{x}"),
  ("unknownDischarge p r l", .unknownDischarge "{p}" .hyp "{l}"),
  ("missingField p r f", .missingField "{p}" .hyp "{f}"),
  ("openAssumption l", .openAssumption "{l}"),
  ("unreadableFormula p r e", .unreadableFormula "{p}" .hyp "{e}")
]

/-- `step` は `DError` の文言そのものなので、表には `DError` の行として出る。 -/
def supportTemplates : List (String × SError) := [
  ("claimWithoutFormula c", .claimWithoutFormula "{c}"),
  ("formulaUnreadable c r", .formulaUnreadable "{c}" "{r}"),
  ("wrongFinalConclusion g e", .wrongFinalConclusion "{g}" "{e}"),
  ("premiseNotInSupport p f", .premiseNotInSupport "{p}" "{f}")
]

theorem derivationTemplates_cover (e : Modal.DError) :
    e.ctorIdx ∈ derivationTemplates.map (·.2.ctorIdx) := by
  cases e <;> simp [derivationTemplates, Modal.DError.ctorIdx]

theorem supportTemplates_cover (e : SError) :
    e.ctorIdx = (SError.step (.openAssumption "")).ctorIdx ∨ e.ctorIdx ∈ supportTemplates.map (·.2.ctorIdx) := by
  cases e <;> simp [supportTemplates, SError.ctorIdx]

def derivationTests : List (String × Bool) := [
  ("derivation_message_sym", (Modal.DError.ruleNotInSystem "0.1.1" .sym .S4).message ==
    "Step 0.1.1 (sym): rule 'sym' is not available in S4"),
  ("derivation_message_step", (SError.step (.openAssumption "h")).message == "Assumption 'h' is never discharged")
]

def derivationReadmeTable : IO (List (String × Bool)) :=
  checkTable "readme_derivation_message_table" "<!-- derivation-messages:begin -->" "<!-- derivation-messages:end -->"
    ((derivationTemplates.map fun (sig, e) =>
        let msg := ruleSubst.foldl (fun m (x, y) => m.replace x y) e.message
        s!"| `{sig}` | `{msg}` |") ++
     supportTemplates.map fun (sig, e) => s!"| `{sig}` | `{e.message}` |")

def all : IO (List (String × Bool)) :=
  return tests ++ matchTests ++ derivationTests ++ (← readmeTable) ++ (← matchReadmeTable) ++
    (← derivationReadmeTable)

end Test.ErrorTest
