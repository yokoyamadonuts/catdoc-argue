import CatdocArgue.Data

/-! Short constructors for hand-written arguments in the tests.
`p*` builds an element that comes from the paper (location `§1`), `q*` one that the AI proposed. -/

namespace Test.Build
open CatdocArgue

def pc (id : String) (role : Role) (speaker : Speaker := .author) : Claim :=
  { id, text := id, role, speaker, origin := .paper "§1", formula := none }

def qc (id : String) (role : Role) (speaker : Speaker := .author) : Claim :=
  { id, text := id, role, speaker, origin := .proposed "r", formula := none }

def ps (id : String) (premises : List String) (conclusion : String)
    (discharges : List String := []) : Support :=
  { id, premises, conclusion, discharges, origin := .paper "§1" }

def qs (id : String) (premises : List String) (conclusion : String)
    (discharges : List String := []) : Support :=
  { id, premises, conclusion, discharges, origin := .proposed "r" }

def po (id : String) (premises : List String) (target : Target) (conceded : Bool := false) : Objection :=
  { id, premises, target, conceded, origin := .paper "§1" }

def pr (id : String) (premises : List String) (objection : String) (aim : Aim) : Reply :=
  { id, premises, objection, aim, origin := .paper "§1" }

def qr (id : String) (premises : List String) (objection : String) (aim : Aim) : Reply :=
  { id, premises, objection, aim, origin := .proposed "r" }

def mk (claims : List Claim) (supports : List Support) (objections : List Objection := [])
    (replies : List Reply := []) (limit : Nat := 20) : Argument :=
  { claims, supports, objections, replies, limit }

end Test.Build
