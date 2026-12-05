import CatdocArgue.Json
import CatdocArgue.Report

/-! Encoding `Report` as the output JSON (keys sorted, no whitespace). -/

namespace CatdocArgue

def strArr (xs : List String) : Json := .arr (xs.map Json.str).toArray

def encodeTree : Tree → Json
  | .leaf c => Json.mkObj [("claim", .str c)]
  | .node s kids =>
    Json.mkObj [("from", .arr (kids.attach.map fun ⟨k, _⟩ => encodeTree k).toArray), ("support", .str s)]

def encodeFindings (f : Findings) (extra : List (String × Json)) : Json :=
  Json.mkObj ([
    ("ungrounded", strArr f.ungrounded),
    ("circular", strArr f.circular),
    ("unansweredObjections", strArr f.unanswered),
    ("conclusionOnlyReplies", strArr f.conclusionOnly),
    ("reached", strArr f.reached)] ++ extra)

def encodeDocument : Findings × List (String × String) × List (String × String) → Json
  | (f, unnecessary, choke) => encodeFindings f [
    ("unnecessaryPremises", .arr (unnecessary.map fun (c, p) =>
      Json.mkObj [("conclusion", .str c), ("premise", .str p)]).toArray),
    ("chokepoints", .arr (choke.map fun (c, x) =>
      Json.mkObj [("conclusion", .str c), ("claim", .str x)]).toArray)]

def encodeWithProposals : Findings × List (String × Tree) × Bool → Json
  | (f, alts, atLimit) => encodeFindings f [
    ("alternatives", .arr (alts.map fun (c, t) =>
      Json.mkObj [("conclusion", .str c), ("tree", encodeTree t)]).toArray),
    ("alternativesAtLimit", .bool atLimit)]

/-- `{"errors":[...],"document":...,"withProposals":...}`, compressed. -/
def encodeReport (r : Report) : String :=
  (Json.mkObj [
    ("errors", .arr (r.errors.map fun e => Json.str e.message).toArray),
    ("document", match r.document with | some p => encodeDocument p | none => .null),
    ("withProposals", match r.withProposals with | some w => encodeWithProposals w | none => .null)]).compress

/-- `{"error":"<reason>"}`, compressed: the output when the input cannot be read. -/
def encodeError (e : String) : String :=
  (Json.mkObj [("error", Json.str e)]).compress

end CatdocArgue
