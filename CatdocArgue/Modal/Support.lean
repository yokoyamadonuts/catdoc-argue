import CatdocArgue.Data
import CatdocArgue.Modal.Soundness

/-! # 支えの導出の結果

支えに導出が付いていれば、それを検査する。支えが「検査済み」(`checked`)になるのは、次のすべてが成り立つとき:

1. 支えの前提と結論の主張が、どれも読める式(`formula`)を持つ。
2. 導出が検査を通る(`checkDerivation` が `.ok c`)。解消されていない仮定は残らない。
3. 導出の結論が、`@` での結論の主張の式と α同値。
4. 導出の `premise` の葉の式が、どれも支えの前提の主張の式のどれかと α同値。一致しないものは、
   書かれていない前提の候補(`missingPremises`)として返す。

`support_checked_sound`:検査済みの支えは、体系のクラスに入るどのモデル、どの解釈、どの世界でも、
前提の主張の式がすべて成り立てば、結論の主張の式が成り立つ。 -/

namespace CatdocArgue
open Modal

inductive DStatus
  | checked
  | failed
  | unchecked
  deriving Repr, DecidableEq

def DStatus.name : DStatus → String
  | .checked => "checked"
  | .failed => "failed"
  | .unchecked => "unchecked"

inductive SError
  | step (e : DError)
  | claimWithoutFormula (c : String)
  | formulaUnreadable (c reason : String)
  /-- 導出の結論と、期待した結論(どちらも書き出した式)。 -/
  | wrongFinalConclusion (got expected : String)
  /-- 段の位置と、`premise` の葉の式(入力の綴り)。 -/
  | premiseNotInSupport (p f : String)
  deriving Repr, DecidableEq

/-- 支えの導出の誤りの文言。README の「導出の検査の文言」の表と、`Test/ErrorTest.lean` が突き合わせる。 -/
def SError.message : SError → String
  | .step e => e.message
  | .claimWithoutFormula c => s!"Claim '{c}' has no formula"
  | .formulaUnreadable c r => s!"Cannot read the formula of claim '{c}': {r}"
  | .wrongFinalConclusion g e => s!"The derivation ends at '{g}', expected '{e}'"
  | .premiseNotInSupport p f => s!"Step {p} (premise): '{f}' is not a premise of this support"

structure DerivationResult where
  support : String
  status : DStatus
  errors : List SError
  missingPremises : List String
  deriving Repr, DecidableEq

/-- 主張 `c` の式。式がない、または読めなければ、その理由。 -/
def Argument.claimFormula (a : Argument) (c : String) : Except SError Formula :=
  match a.claims.find? (·.id == c) with
  | none => .error (.claimWithoutFormula c)
  | some cl => match cl.formula with
    | none => .error (.claimWithoutFormula c)
    | some t => match parseFormula t with
      | .ok f => .ok f
      | .error r => .error (.formulaUnreadable c r)

/-- 主張 `c` の式を読んだもの。式がない、または読めなければ `none`。 -/
def Argument.formulaOf (a : Argument) (c : String) : Option Formula :=
  match a.claimFormula c with
  | .ok f => some f
  | .error _ => none

/-- 判断を書き出す。`@` で成り立つ式は式だけ、ほかの世界は `w: A`、到達は `R w v`。 -/
def renderJudgment : Judgment → String
  | .holds w f => if w = "@" then f.render else s!"{w}: {f.render}"
  | .rel w v => s!"R {w} {v}"

/-- `premise` の葉を、入力の綴りで重なりを除く(最初に現れたもの)。 -/
def dedupPremises (qs : List PremiseUse) : List PremiseUse :=
  qs.foldl (fun acc q => if acc.any (·.text == q.text) then acc else acc ++ [q]) []

/-- 支えの前提の主張の式(読めたもの)。 -/
def premiseFormulas (a : Argument) (s : Support) : List Formula := s.premises.filterMap a.formulaOf

/-- 導出の結論が、`@` での結論の主張の式と一致する。 -/
def concludes (a : Argument) (s : Support) (c : Checked) : Bool :=
  match a.formulaOf s.conclusion with
  | some g => c.concl.eqv (.holds "@" g)
  | none => false

/-- 支えの前提の主張のどれとも一致しない `premise` の葉(綴りで重なりを除く)。 -/
def missingUses (a : Argument) (s : Support) (c : Checked) : List PremiseUse :=
  dedupPremises (c.premises.filter fun q => !((premiseFormulas a s).any q.formula.alphaEq))

/-- 検査済みの条件:仮定が残らず、結論が一致し、葉がすべて支えの前提のどれかと一致する。 -/
def finishOk (a : Argument) (s : Support) (c : Checked) : Bool :=
  c.«open».isEmpty && concludes a s c && c.premises.all fun q => (premiseFormulas a s).any q.formula.alphaEq

def conclusionErrors (a : Argument) (s : Support) (c : Checked) : List SError :=
  match a.formulaOf s.conclusion with
  | some g => if concludes a s c then [] else [.wrongFinalConclusion (renderJudgment c.concl) g.render]
  | none => []

/-- 検査に通った導出 `c` を、支え `s` の前提と結論に照らす。 -/
def finish (a : Argument) (s : Support) (c : Checked) : DerivationResult :=
  { support := s.id, status := if finishOk a s c then .checked else .failed,
    errors := conclusionErrors a s c ++ (missingUses a s c).map fun q => .premiseNotInSupport q.step q.text,
    missingPremises := (missingUses a s c).map (·.text) }

/-- 支えの前提と結論の主張の式が、ない、または読めない理由。 -/
def claimErrors (a : Argument) (s : Support) : List SError :=
  (dedup (s.premises ++ [s.conclusion])).filterMap fun c =>
    match a.claimFormula c with
    | .ok _ => none
    | .error e => some e

/-- 支え `s` の導出の結果。導出がなければ `unchecked`。 -/
def derivationResult (a : Argument) (s : Support) : DerivationResult :=
  match s.derivation with
  | none => { support := s.id, status := .unchecked, errors := [], missingPremises := [] }
  | some d =>
    match claimErrors a s with
    | e :: es => { support := s.id, status := .failed, errors := e :: es, missingPremises := [] }
    | [] => match checkDerivation a.system d with
      | .error es => { support := s.id, status := .failed, errors := es.map .step, missingPremises := [] }
      | .ok c => finish a s c

theorem finish_checked_sound {a : Argument} {s : Support} {c : Checked}
    (hc : checkDerivation a.system d = .ok c) (h : (finish a s c).status = .checked) :
    ∀ (M : Model), M.InClass a.system → ∀ (ι : String → M.D) (w : M.W),
      (∀ p ∈ s.premises, ∀ f, a.formulaOf p = some f → Holds M ι [] w f) →
      ∀ g, a.formulaOf s.conclusion = some g → Holds M ι [] w g := by
  unfold finish at h
  split at h
  · rename_i hok
    simp only [finishOk, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, List.any_eq_true] at hok
    obtain ⟨⟨hopen, hconc⟩, hprem⟩ := hok
    intro M hM ι w hp g hg
    simp only [concludes, hg] at hconc
    have := checkDerivation_sound hc M hM ι (fun _ => w)
      (by
        intro q hq
        obtain ⟨f, hf, hqf⟩ := hprem q hq
        obtain ⟨p, hpm, hpf⟩ := List.mem_filterMap.1 hf
        exact (holds_alphaEq hqf ι [] w).2 (hp p hpm f hpf))
      (by rw [hopen]; intro j hj; simp at hj)
    exact (holdsJ_eqv hconc ι (fun _ => w)).1 this
  · simp at h

/-- 検査済みの支えは、体系のクラスに入るどのモデル、パラメータのどの解釈、どの世界 `w` でも、
前提の主張の式がすべて `w` で成り立てば、結論の主張の式が `w` で成り立つ。 -/
theorem support_checked_sound {a : Argument} {s : Support} (h : (derivationResult a s).status = .checked) :
    ∀ (M : Model), M.InClass a.system → ∀ (ι : String → M.D) (w : M.W),
      (∀ p ∈ s.premises, ∀ f, a.formulaOf p = some f → Holds M ι [] w f) →
      ∀ g, a.formulaOf s.conclusion = some g → Holds M ι [] w g := by
  unfold derivationResult at h
  split at h
  · simp at h
  · rename_i d _
    split at h
    · simp at h
    · split at h
      · simp at h
      · rename_i c hc
        exact finish_checked_sound hc h

end CatdocArgue
