import CatdocArgue.Data

/-! Short constructors for hand-written arguments in the tests.
`d*` builds an element that comes from the document (location `§1`), `q*` one that the AI proposed. -/

namespace Test.Build
open CatdocArgue

def dc (id : String) (role : Role) (side : Side := .proponent) : Claim :=
  { id, text := id, role, side, origin := .document "§1", speaker := none, formula := none }

def qc (id : String) (role : Role) (side : Side := .proponent) : Claim :=
  { id, text := id, role, side, origin := .proposed "r", speaker := none, formula := none }

def ds (id : String) (premises : List String) (conclusion : String)
    (discharges : List String := []) : Support :=
  { id, premises, conclusion, discharges, origin := .document "§1" }

def qs (id : String) (premises : List String) (conclusion : String)
    (discharges : List String := []) : Support :=
  { id, premises, conclusion, discharges, origin := .proposed "r" }

def dobj (id : String) (premises : List String) (target : Target) (conceded : Bool := false) : Objection :=
  { id, premises, target, conceded, origin := .document "§1" }

def drep (id : String) (premises : List String) (objection : String) (aim : Aim) : Reply :=
  { id, premises, objection, aim, origin := .document "§1" }

def qrep (id : String) (premises : List String) (objection : String) (aim : Aim) : Reply :=
  { id, premises, objection, aim, origin := .proposed "r" }

def mk (claims : List Claim) (supports : List Support) (objections : List Objection := [])
    (replies : List Reply := []) (limit : Nat := 20) : Argument :=
  { claims, supports, objections, replies, limit }

end Test.Build
