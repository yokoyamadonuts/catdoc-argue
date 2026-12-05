import CatdocArgue.Export

/-! 支えの導出の結果(計画3 Task 5)。入力は JSON の文字列から読む。 -/

namespace Test.SupportDerivationTest
open CatdocArgue

def q (s : String) : String := "\"" ++ s ++ "\""

def claim (id role : String) (formula : Option String) : String :=
  "{\"id\":" ++ q id ++ ",\"text\":" ++ q id ++ ",\"role\":" ++ q role ++
  ",\"side\":\"proponent\",\"origin\":{\"kind\":\"document\",\"location\":\"§1\"}" ++
  (match formula with | some f => ",\"formula\":" ++ q f | none => "") ++ "}"

def support (id : String) (premises : List String) (conclusion : String) (derivation : Option String) : String :=
  "{\"id\":" ++ q id ++ ",\"premises\":[" ++ ",".intercalate (premises.map q) ++ "],\"conclusion\":" ++
  q conclusion ++ ",\"origin\":{\"kind\":\"document\",\"location\":\"§2\"}" ++
  (match derivation with | some d => ",\"derivation\":" ++ d | none => "") ++ "}"

def argument (system : Option String) (claims supports : List String) : String :=
  "{" ++ (match system with | some s => "\"system\":" ++ q s ++ "," | none => "") ++
  "\"claims\":[" ++ ",".intercalate claims ++ "],\"supports\":[" ++ ",".intercalate supports ++ "]}"

/-- 節。`fields` は `"rule"` のほかの欄(JSON の断片)。 -/
def step (rule : String) (fields : String) (kids : List String := []) : String :=
  "{\"rule\":" ++ q rule ++ "," ++ fields ++
  (if kids.isEmpty then "" else ",\"from\":[" ++ ",".intercalate kids ++ "]") ++ "}"

def at_ (w f : String) : String := "\"world\":" ++ q w ++ ",\"formula\":" ++ q f

/-- Plantinga の論証の芯(`cases/modal-plantinga-s5` と同じ形)。 -/
def plantinga : String :=
  step "diaE" (at_ "@" "G" ++ ",\"fresh\":\"v\",\"discharges\":[\"h1\",\"h2\"]") [
    step "premise" (at_ "@" "(dia (box G))"),
    step "boxE" (at_ "@" "G") [
      step "hyp" ("\"label\":\"h2\"," ++ at_ "v" "(box G)"),
      step "sym" "\"rel\":[\"v\",\"@\"]" [step "hyp" "\"label\":\"h1\",\"rel\":[\"@\",\"v\"]"]]]

def plantingaArg (system : Option String) (f1 : Option String := some "(dia (box G))") : String :=
  argument system [claim "c1" "premise" f1, claim "c2" "conclusion" (some "G")]
    [support "s1" ["c1"] "c2" (some plantinga)]

def results (input : String) : List DerivationResult :=
  match decodeArgument input with
  | .ok a => match (argue a).derivations with
    | some ds => ds
    | none => []
  | .error _ => []

def messages (input : String) : List (String × String × List String) :=
  (results input).map fun r => (r.status.name, r.support, r.errors.map (·.message))

/-- 報告から導出の結果を除いたもの(構造の検査と型の照らし合わせ)。 -/
def withoutDerivations (input : String) : String :=
  match decodeArgument input with
  | .ok a => let r := argue a; encodeReport { r with derivations := none }
  | .error e => e

def tests : List (String × Bool) := [
  ("plantinga_default_S5", messages (plantingaArg none) == [("checked", "s1", [])]),
  ("plantinga_S4", messages (plantingaArg (some "S4")) ==
    [("failed", "s1", ["Step 0.1.1 (sym): rule 'sym' is not available in S4"])]),
  ("claim_without_formula", (results (plantingaArg none none)).map (·.errors) == [[.claimWithoutFormula "c1"]]),
  ("formula_unreadable", messages (plantingaArg none (some "(dia (box G)")) ==
    [("failed", "s1", ["Cannot read the formula of claim 'c1': missing ')'"])]),
  ("formula_unreadable_keeps_structure",
    withoutDerivations (plantingaArg none (some "(dia (box G)")) == withoutDerivations (plantingaArg none)),
  ("missing_premise", (results (argument none [claim "c1" "premise" (some "G"), claim "c2" "conclusion" (some "H")]
      [support "s1" ["c1"] "c2" (some (step "impE" (at_ "@" "H")
        [step "premise" (at_ "@" "(imp G H)"), step "premise" (at_ "@" "G")]))])).map
      (fun r => (r.status, r.missingPremises, r.errors)) ==
    [(.failed, ["(imp G H)"], [.premiseNotInSupport "0.0" "(imp G H)"])]),
  ("alpha", messages (argument none
      [claim "c1" "premise" (some "(forall x (P x))"), claim "c2" "conclusion" (some "(P a)")]
      [support "s1" ["c1"] "c2" (some (step "forallE" (at_ "@" "(P a)" ++ ",\"term\":\"a\"")
        [step "premise" (at_ "@" "(forall y (P y))")]))]) == [("checked", "s1", [])]),
  ("wrong_final_conclusion", messages (argument none
      [claim "c1" "premise" (some "(and P Q)"), claim "c2" "conclusion" (some "Q")]
      [support "s1" ["c1"] "c2" (some (step "andE1" (at_ "@" "P") [step "premise" (at_ "@" "(and P Q)")]))]) ==
    [("failed", "s1", ["The derivation ends at 'P', expected 'Q'"])]),
  ("unchecked", messages (argument none [claim "c1" "premise" none, claim "c2" "conclusion" none]
      [support "s1" ["c1"] "c2" none]) == [("unchecked", "s1", [])]),
  ("step_formula_unreadable", messages (argument none
      [claim "c1" "premise" (some "P"), claim "c2" "conclusion" (some "P")]
      [support "s1" ["c1"] "c2" (some (step "premise" (at_ "@" "(P")))]) ==
    [("failed", "s1", ["Step 0 (premise): cannot read the formula: missing ')'"])]),
  ("system_bad", match decodeArgument (argument (some "S6") [] []) with
    | .error e => e == "system: expected one of K, T, S4, S5"
    | .ok _ => false),
  ("rule_bad", match decodeArgument (argument none [claim "c1" "premise" (some "P"), claim "c2" "conclusion" (some "P")]
      [support "s1" ["c1"] "c2" (some (step "magic" (at_ "@" "P")))]) with
    | .error e => e.startsWith "supports[0].derivation.rule: expected one of hyp, premise"
    | .ok _ => false)
]

def all : IO (List (String × Bool)) := pure tests

end Test.SupportDerivationTest
