import CatdocArgue.Json
import CatdocArgue.Report
import CatdocArgue.Scheme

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

def encodeRoute (r : Route) : Json :=
  Json.mkObj [("conclusion", .str r.conclusion), ("reached", .bool r.reached),
    ("singleRoute", .bool r.singleRoute), ("blockedBy", strArr r.blockedBy)]

def encodeDocument :
    Findings × List (String × String) × List (String × String) × List Route × List String → Json
  | (f, unnecessary, choke, rs, unused) => encodeFindings f [
    ("unnecessaryPremises", .arr (unnecessary.map fun (c, p) =>
      Json.mkObj [("conclusion", .str c), ("premise", .str p)]).toArray),
    ("chokepoints", .arr (choke.map fun (c, x) =>
      Json.mkObj [("conclusion", .str c), ("claim", .str x)]).toArray),
    ("routes", .arr (rs.map encodeRoute).toArray),
    ("unusedClaims", strArr unused)]

def encodeWithProposals : Findings × List (String × Tree) × Bool → Json
  | (f, alts, atLimit) => encodeFindings f [
    ("alternatives", .arr (alts.map fun (c, t) =>
      Json.mkObj [("conclusion", .str c), ("tree", encodeTree t)]).toArray),
    ("alternativesAtLimit", .bool atLimit)]

def encodeMatchResult (m : MatchResult) : Json :=
  Json.mkObj [
    ("id", .str m.id), ("scheme", .str m.scheme),
    ("errors", .arr (m.errors.map fun e => Json.str e.message).toArray),
    ("valid", .bool m.errors.isEmpty),
    ("missingRoles", strArr m.missingRoles), ("missingArrows", strArr m.missingArrows),
    ("proposedArrows", strArr m.proposedArrows)]

def encodeDerivationResult (d : DerivationResult) : Json :=
  Json.mkObj [
    ("support", .str d.support), ("status", .str d.status.name),
    ("errors", .arr (d.errors.map fun e => Json.str e.message).toArray),
    ("missingPremises", strArr d.missingPremises)]

/-- `{"derivations":...,"document":...,"errors":[...],"schemeMatches":...,"withProposals":...}`, compressed. -/
def encodeReport (r : Report) : String :=
  (Json.mkObj [
    ("errors", .arr (r.errors.map fun e => Json.str e.message).toArray),
    ("document", match r.document with | some p => encodeDocument p | none => .null),
    ("withProposals", match r.withProposals with | some w => encodeWithProposals w | none => .null),
    ("schemeMatches", match r.schemeMatches with
      | some ms => .arr (ms.map encodeMatchResult).toArray
      | none => .null),
    ("derivations", match r.derivations with
      | some ds => .arr (ds.map encodeDerivationResult).toArray
      | none => .null)]).compress

/-- `{"error":"<reason>"}`, compressed: the output when the input cannot be read. -/
def encodeError (e : String) : String :=
  (Json.mkObj [("error", Json.str e)]).compress

def encodeSRole (r : SRole) : Json :=
  Json.mkObj [("id", .str r.id), ("label", .str r.label),
    ("role", match r.role with | some k => .str k.name | none => .null)]

def encodeSArrow (f : SArrow) : Json :=
  Json.mkObj [("id", .str f.id), ("label", .str f.label), ("premises", strArr f.premises),
    ("conclusion", .str f.conclusion), ("discharges", strArr f.discharges)]

def encodeScheme (s : Scheme) : Json :=
  Json.mkObj [("id", .str s.id), ("name", .str s.name), ("description", .str s.description),
    ("roles", .arr (s.roles.map encodeSRole).toArray), ("arrows", .arr (s.arrows.map encodeSArrow).toArray)]

/-- `{"schemes":[...]}`, compressed: the list of argument schemes, in the given order. -/
def encodeSchemes (ss : List Scheme) : String :=
  (Json.mkObj [("schemes", .arr (ss.map encodeScheme).toArray)]).compress

end CatdocArgue
