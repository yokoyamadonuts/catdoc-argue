import CatdocArgue.Modal.Parse
import CatdocArgue.Modal.Semantics

/-! # 導出の木(ラベル付き自然演繹)

各節の結論は「世界 w で A」(`holds`)か「w から v に到達できる」(`rel`)。入力の木(`DNode`)は式を
文字列のまま持ち、検査器(`Check.lean`)が段ごとに読む。読めない式は、その段の誤りになる。 -/

namespace CatdocArgue.Modal

/-- 判断:世界 `w` で `a` が成り立つ、または `w` から `v` に到達できる。 -/
inductive Judgment
  | holds (w : String) (a : Formula)
  | rel (w v : String)
  deriving Repr, DecidableEq

/-- 入力に書かれた判断。式は入力の綴りのまま。 -/
inductive Stated
  | holds (w text : String)
  | rel (w v : String)
  deriving Repr, DecidableEq

inductive Rule
  | hyp | premise | botE | andI | andE1 | andE2 | orI1 | orI2 | orE | impI | impE | raa
  | forallI | forallE | existsI | existsE | boxI | boxE | diaI | diaE | refl | trans | sym
  deriving Repr, DecidableEq

/-- 規則の名前(入力の JSON の値と同じ綴り)。 -/
def Rule.name : Rule → String
  | .hyp => "hyp" | .premise => "premise" | .botE => "botE" | .andI => "andI" | .andE1 => "andE1"
  | .andE2 => "andE2" | .orI1 => "orI1" | .orI2 => "orI2" | .orE => "orE" | .impI => "impI"
  | .impE => "impE" | .raa => "raa" | .forallI => "forallI" | .forallE => "forallE"
  | .existsI => "existsI" | .existsE => "existsE" | .boxI => "boxI" | .boxE => "boxE"
  | .diaI => "diaI" | .diaE => "diaE" | .refl => "refl" | .trans => "trans" | .sym => "sym"

def Rule.all : List Rule :=
  [.hyp, .premise, .botE, .andI, .andE1, .andE2, .orI1, .orI2, .orE, .impI, .impE, .raa,
   .forallI, .forallE, .existsI, .existsE, .boxI, .boxE, .diaI, .diaE, .refl, .trans, .sym]

def Rule.ofName? (s : String) : Option Rule := Rule.all.find? (·.name == s)

/-- 到達関係の規則は体系による。`refl` は T 以上、`trans` は S4 以上、`sym` は S5 だけ。ほかはどの体系でも使える。 -/
def Rule.allowedIn : Rule → System → Bool
  | .refl, s => s != .K
  | .trans, s => s == .S4 || s == .S5
  | .sym, s => s == .S5
  | _, _ => true

/-- 導出の木の節。`from` の部分木が `kids`。 -/
structure DNode where
  rule : Rule
  concl : Stated
  kids : List DNode := []
  label : Option String := none
  discharges : List String := []
  fresh : Option String := none
  term : Option String := none

mutual
def DNode.decEq : (s t : DNode) → Decidable (s = t)
  | ⟨r1, c1, k1, l1, d1, f1, t1⟩, ⟨r2, c2, k2, l2, d2, f2, t2⟩ =>
    if h : r1 = r2 ∧ c1 = c2 ∧ l1 = l2 ∧ d1 = d2 ∧ f1 = f2 ∧ t1 = t2 then
      match DNode.decEqList k1 k2 with
      | isTrue hk => isTrue (by obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h; subst h1 h2 h3 h4 h5 h6 hk; rfl)
      | isFalse hk => isFalse (fun e => by cases e; exact hk rfl)
    else isFalse (fun e => by cases e; exact h ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
def DNode.decEqList : (ks ls : List DNode) → Decidable (ks = ls)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (fun e => by cases e)
  | _ :: _, [] => isFalse (fun e => by cases e)
  | k :: ks, l :: ls =>
    match DNode.decEq k l, DNode.decEqList ks ls with
    | isTrue h1, isTrue h2 => isTrue (by subst h1; subst h2; rfl)
    | isFalse h1, _ => isFalse (fun e => by cases e; exact h1 rfl)
    | _, isFalse h2 => isFalse (fun e => by cases e; exact h2 rfl)
end

instance : DecidableEq DNode := DNode.decEq

/-- 検査で見つけた誤り。`p` は段の位置(根が `0`、`from` の何番目かを `.` でつなぐ)。 -/
inductive DError
  | ruleNotInSystem (p : String) (r : Rule) (s : System)
  | badShape (p : String) (r : Rule)
  | wrongConclusion (p : String) (r : Rule)
  | notFresh (p : String) (r : Rule) (x : String)
  | unknownDischarge (p : String) (r : Rule) (l : String)
  | missingField (p : String) (r : Rule) (field : String)
  | openAssumption (l : String)
  | unreadableFormula (p : String) (r : Rule) (reason : String)
  deriving Repr, DecidableEq

/-- 導出の誤りの文言。README の「導出の検査の文言」の表と、`Test/ErrorTest.lean` が突き合わせる。 -/
def DError.message : DError → String
  | .ruleNotInSystem p r s => s!"Step {p} ({r.name}): rule '{r.name}' is not available in {s.name}"
  | .badShape p r => s!"Step {p} ({r.name}): the premises do not have the form the rule needs"
  | .wrongConclusion p r => s!"Step {p} ({r.name}): the stated conclusion does not follow by this rule"
  | .notFresh p r x => s!"Step {p} ({r.name}): '{x}' must be fresh but occurs elsewhere"
  | .unknownDischarge p r l => s!"Step {p} ({r.name}) discharges '{l}', which is not an assumption above it"
  | .missingField p r f => s!"Step {p} ({r.name}) needs the field '{f}'"
  | .openAssumption l => s!"Assumption '{l}' is never discharged"
  | .unreadableFormula p r e => s!"Step {p} ({r.name}): cannot read the formula: {e}"

namespace Judgment

/-- 判断の一致:世界が同じで、式が α同値。 -/
def eqv : Judgment → Judgment → Bool
  | .holds w a, .holds v b => w == v && a.alphaEq b
  | .rel w v, .rel w' v' => w == w' && v == v'
  | _, _ => false

/-- 判断に現れるパラメータの名前。 -/
def names : Judgment → List String
  | .holds _ a => a.names
  | .rel _ _ => []

/-- 判断に現れる世界の名前。 -/
def worlds : Judgment → List String
  | .holds w _ => [w]
  | .rel w v => [w, v]

end Judgment

end CatdocArgue.Modal
