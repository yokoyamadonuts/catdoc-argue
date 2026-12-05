import CatdocArgue.Modal.Parse

/-! 式の読み書き、α同値、代入(計画3 Task 1)。 -/

namespace Test.FormulaTest
open CatdocArgue.Modal

def p (s : String) : Formula := match parseFormula s with
  | .ok a => a
  | .error _ => .atom "PARSE-ERROR" []

def isErr (s : String) : Bool := match parseFormula s with
  | .ok _ => false
  | .error _ => true

def same (s t : String) : Bool := match parseFormula s, parseFormula t with
  | .ok a, .ok b => a.alphaEq b
  | _, _ => false

/-- 量化子の本体。 -/
def body : Formula → Formula
  | .all _ a | .ex _ a => a
  | a => a

def roundTrip (s : String) : Bool := match parseFormula s with
  | .ok a => match parseFormula a.render with
    | .ok b => a.alphaEq b
    | .error _ => false
  | .error _ => false

def tests : List (String × Bool) := [
  ("alpha_forall", same "(forall x (P x))" "(forall y (P y))"),
  ("alpha_differs", !same "(forall x (P x y))" "(forall y (P y y))"),
  ("names", (p "(forall x (P x y))").names == ["y"]),
  ("instantiate", ((body (p "(forall x (exists y (R x y)))")).instantiate "a").alphaEq (p "(exists y (R a y))")),
  ("instantiate_no_capture_render",
    ((body (p "(forall x (exists y (R x y)))")).instantiate "y").render == "(exists y1 (R y y1))"),
  ("instantiate_no_capture",
    ((body (p "(forall x (exists y (R x y)))")).instantiate "y").alphaEq (p "(exists z (R y z))")),
  ("not", p "(not P)" == .imp (.atom "P" []) .bot),
  ("bot", p "bot" == .bot),
  ("atom_bare", p "P" == .atom "P" []),
  ("shadow", p "(forall x (forall x (P x)))" == .all "x" (.all "x" (.atom "P" [.bvar 0]))),
  ("outer", p "(forall x (forall y (R x y)))" == .all "x" (.all "y" (.atom "R" [.bvar 1, .bvar 0]))),
  ("err_and_one", isErr "(and P)"),
  ("err_forall_no_var", isErr "(forall (P x))"),
  ("err_box_empty", isErr "(box)"),
  ("err_unclosed", isErr "(dia (box G)"),
  ("err_trailing", isErr "P Q"),
  ("err_empty", isErr "  "),
  ("err_reserved_arg", isErr "(P box)"),
  ("err_bare_reserved", isErr "box"),
  ("render_simple", (p "(imp (box (P a)) (dia (not Q)))").render == "(imp (box (P a)) (dia (not Q)))"),
  ("render_collision", (p "(and (Q x x1) (forall x (P x)))").render == "(and (Q x x1) (forall x2 (P x2)))"),
  ("round_trip_1", roundTrip "(forall x (exists y (and (R x y) (box (P y)))))"),
  ("round_trip_2", roundTrip "(forall x (forall x (P x)))"),
  ("round_trip_3", roundTrip "(or (not (dia G)) (imp bot (Q a b)))"),
  ("round_trip_4", roundTrip "(exists bot1 (forall y (R bot1 y z)))")
]

def all : IO (List (String × Bool)) := pure tests

end Test.FormulaTest
