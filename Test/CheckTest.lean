import CatdocArgue.Modal.Check

/-! 導出の検査器(計画3 Task 3)。木は手で作る。 -/

namespace Test.CheckTest
open CatdocArgue.Modal

def hyp (l w text : String) : DNode := { rule := .hyp, concl := .holds w text, label := some l }
def hypR (l w v : String) : DNode := { rule := .hyp, concl := .rel w v, label := some l }
def prem (text : String) : DNode := { rule := .premise, concl := .holds "@" text }
def nd (r : Rule) (w text : String) (kids : List DNode) (discharges : List String := [])
    (fresh term : Option String := none) : DNode :=
  { rule := r, concl := .holds w text, kids, discharges, fresh, term }
def ndR (r : Rule) (w v : String) (kids : List DNode) : DNode := { rule := r, concl := .rel w v, kids }

def f (s : String) : Formula := match parseFormula s with
  | .ok a => a
  | .error _ => .atom "PARSE-ERROR" []

/-- Plantinga の論証の芯:`@ : ◇□G` から `@ : G`。`diaE` で新しい世界 `v` と `R @ v`、`v : □G` を置き、
`sym` で `R v @` を出して `boxE` で `@ : G`。 -/
def plantinga : DNode :=
  nd .diaE "@" "G" [
    prem "(dia (box G))",
    nd .boxE "@" "G" [hyp "h2" "v" "(box G)", ndR .sym "v" "@" [hypR "h1" "@" "v"]]
  ] (discharges := ["h1", "h2"]) (fresh := some "v")

/-- Barcan 式 ∀x□P(x) → □∀x P(x) の芯。定義域が一定なので K で通る。 -/
def barcan : DNode :=
  nd .boxI "@" "(box (forall x (P x)))" [
    nd .forallI "v" "(forall y (P y))" [
      nd .boxE "v" "(P a)" [
        nd .forallE "@" "(box (P a))" [prem "(forall x (box (P x)))"] (term := some "a"),
        hypR "h" "@" "v"]
    ] (fresh := some "a")
  ] (discharges := ["h"]) (fresh := some "v")

/-- 二重否定の除去:`@ : ¬¬P` から `@ : P`(`raa`)。 -/
def dne : DNode :=
  nd .raa "@" "P" [nd .impE "@" "bot" [prem "(not (not P))", hyp "h" "@" "(not P)"]] (discharges := ["h"])

/-- 場合分け:`@ : P ∨ Q`、`@ : P → R`、`@ : Q → R` から `@ : R`。 -/
def cases3 : DNode :=
  nd .orE "@" "R" [
    prem "(or P Q)",
    nd .impE "@" "R" [prem "(imp P R)", hyp "a" "@" "P"],
    nd .impE "@" "R" [prem "(imp Q R)", hyp "b" "@" "Q"]
  ] (discharges := ["a", "b"])

/-- `∃x P(x)` と `∀x (P x → Q)` から `Q`。 -/
def exE : DNode :=
  nd .existsE "@" "Q" [
    prem "(exists x (P x))",
    nd .impE "@" "Q" [nd .forallE "@" "(imp (P c) Q)" [prem "(forall y (imp (P y) Q))"] (term := some "c"),
      hyp "h" "@" "(P c)"]
  ] (discharges := ["h"]) (fresh := some "c")

/-- 固有変数 `a` が `premise` の葉 `(P a)` に現れる(Review Focus 1)。 -/
def forallNotFresh : DNode :=
  nd .forallI "@" "(forall x (P x))" [prem "(P a)"] (fresh := some "a")

/-- `existsE` の固有変数 `a` が、∃ の本体に現れる。 -/
def existsNotFresh : DNode :=
  nd .existsE "@" "(R a a)" [prem "(exists x (R x a))", hyp "h" "@" "(R a a)"]
    (discharges := ["h"]) (fresh := some "a")

/-- `boxI` の新しい世界 `v` が、ほかの仮定 `R @ v`(`h9`)に現れる(Review Focus 2)。 -/
def boxNotFresh : DNode :=
  nd .boxI "@" "(box P)" [
    nd .andE1 "v" "P" [
      nd .andI "v" "(and P P)" [
        nd .boxE "v" "P" [hyp "g" "@" "(box P)", hypR "h" "@" "v"],
        nd .boxE "v" "P" [hyp "g" "@" "(box P)", hypR "h9" "@" "v"]]]
  ] (discharges := ["h"]) (fresh := some "v")

def errs : Except (List DError) Checked → List DError
  | .error es => es
  | .ok _ => []

def isOk : Except (List DError) Checked → Bool
  | .ok _ => true
  | .error _ => false

def tests : List (String × Bool) := [
  ("plantinga_S5", match checkDerivation .S5 plantinga with
    | .ok c => c.open.isEmpty && c.premises.map (·.formula) == [f "(dia (box G))"] &&
        c.premises.map (·.text) == ["(dia (box G))"] && c.concl == .holds "@" (f "G")
    | .error _ => false),
  ("plantinga_S4", errs (checkDerivation .S4 plantinga) == [.ruleNotInSystem "0.1.1" .sym .S4]),
  ("plantinga_K", errs (checkDerivation .K plantinga) == [.ruleNotInSystem "0.1.1" .sym .K]),
  ("barcan_K", isOk (checkDerivation .K barcan)),
  ("dne_K", isOk (checkDerivation .K dne)),
  ("cases_K", isOk (checkDerivation .K cases3)),
  ("existsE_K", isOk (checkDerivation .K exE)),
  ("open_hyp", errs (checkDerivation .S5 (hyp "h" "@" "P")) == [.openAssumption "h"]),
  ("impI_not_discharging", errs (checkDerivation .S5 (nd .impI "@" "(imp Q P)" [hyp "h" "@" "P"])) ==
    [.openAssumption "h"]),
  ("impI_discharging", isOk (checkDerivation .S5 (nd .impI "@" "(imp P P)" [hyp "h" "@" "P"] (discharges := ["h"])))),
  ("open_dedup", errs (checkDerivation .S5 (nd .andI "@" "(and P P)" [hyp "h" "@" "P", hyp "h" "@" "P"])) ==
    [.openAssumption "h"]),
  ("unknown_discharge", errs (checkDerivation .S5 (nd .impI "@" "(imp P P)" [hyp "h" "@" "P"] (discharges := ["k"]))) ==
    [.unknownDischarge "0" .impI "k"]),
  ("discharge_wrong_judgment", errs (checkDerivation .S5
      (nd .impI "@" "(imp Q P)" [hyp "h" "@" "P"] (discharges := ["h"]))) == [.badShape "0" .impI]),
  ("forall_not_fresh", errs (checkDerivation .S5 forallNotFresh) == [.notFresh "0" .forallI "a"]),
  ("exists_not_fresh", errs (checkDerivation .S5 existsNotFresh) == [.notFresh "0" .existsE "a"]),
  ("box_not_fresh", errs (checkDerivation .S5 boxNotFresh) == [.notFresh "0" .boxI "v"]),
  ("andE1_bad_shape", errs (checkDerivation .S5 (nd .andE1 "@" "P" [prem "(or P Q)"])) == [.badShape "0" .andE1]),
  ("andI_wrong_conclusion", errs (checkDerivation .S5 (nd .andI "@" "(and P R)" [prem "P", prem "Q"])) ==
    [.wrongConclusion "0" .andI]),
  ("refl_K", errs (checkDerivation .K (ndR .refl "@" "@" [])) == [.ruleNotInSystem "0" .refl .K]),
  ("refl_T", isOk (checkDerivation .T (ndR .refl "@" "@" []))),
  ("trans_T", errs (checkDerivation .T (ndR .trans "@" "u" [hypR "a" "@" "v", hypR "b" "v" "u"])) ==
    [.ruleNotInSystem "0" .trans .T]),
  ("premise_not_at_actual", errs (checkDerivation .S5 { rule := .premise, concl := .holds "v" "P" }) ==
    [.wrongConclusion "0" .premise]),
  ("missing_label", errs (checkDerivation .S5 { rule := .hyp, concl := .holds "@" "P" }) ==
    [.missingField "0" .hyp "label"]),
  ("missing_term", errs (checkDerivation .S5 (nd .forallE "@" "(P a)" [prem "(forall x (P x))"])) ==
    [.missingField "0" .forallE "term"]),
  ("unreadable", errs (checkDerivation .S5 (nd .andE1 "@" "(P" [prem "(and P Q)"])) ==
    [.unreadableFormula "0" .andE1 "missing ')'"]),
  ("first_error_left", errs (checkDerivation .S5 (nd .andI "@" "(and P Q)" [nd .andE1 "@" "P" [prem "P"],
    nd .andE1 "@" "Q" [prem "Q"]])) == [.badShape "0.0" .andE1])
]

def all : IO (List (String × Bool)) := pure tests

end Test.CheckTest
