import CatdocArgue.Modal.Check
import CatdocArgue.Modal.SemanticsLemmas

/-! # 検査器の健全性

`checkDerivation_sound`:検査に通った導出について、選んだ体系のクラスに入るすべての Kripke モデル(定義域一定)、
パラメータのすべての解釈 `ι`、世界の名前のすべての割り当て `ρ` で、`premise` の葉が `@` で成り立ち、
解消されていない仮定が成り立てば、結論が成り立つ。

証明は木の構造的帰納法。各節で、前提の部分木の結果が健全(`Checked.Sound`)なら、その節の結果も健全であることを、
規則ごとに示す(`step_sound`)。固有変数の規則では `ι` を、新しい世界の規則では `ρ` を、その名前のところだけ変えて
部分木の健全性を使う。 -/

namespace CatdocArgue.Modal

/-- 判断が成り立つ。`ρ` は世界の名前の割り当て。 -/
def HoldsJ (M : Model) (ι : String → M.D) (ρ : String → M.W) : Judgment → Prop
  | .holds w a => Holds M ι [] (ρ w) a
  | .rel w v => M.R (ρ w) (ρ v)

/-- `premise` の葉がすべて `@` で成り立つ。 -/
def PremOK (M : Model) (ι : String → M.D) (ρ : String → M.W) (ps : List PremiseUse) : Prop :=
  ∀ q ∈ ps, Holds M ι [] (ρ "@") q.formula

/-- 仮定がすべて成り立つ。 -/
def OpenOK (M : Model) (ι : String → M.D) (ρ : String → M.W) (hs : List (String × Judgment)) : Prop :=
  ∀ e ∈ hs, HoldsJ M ι ρ e.2

/-- 部分木の結果が健全:体系 `s` のどのモデル、解釈、割り当てでも、葉と仮定が成り立てば結論が成り立つ。 -/
def Checked.Sound (s : System) (c : Checked) : Prop :=
  ∀ M : Model, M.InClass s → ∀ (ι : String → M.D) (ρ : String → M.W),
    PremOK M ι ρ c.premises → OpenOK M ι ρ c.«open» → HoldsJ M ι ρ c.concl

/-- 前提の結論 `ks` が成り立てば `j` が成り立つ(体系 `s` のどのモデルでも)。 -/
def LocalValid (s : System) (ks : List Judgment) (j : Judgment) : Prop :=
  ∀ M : Model, M.InClass s → ∀ (ι : String → M.D) (ρ : String → M.W),
    (∀ k ∈ ks, HoldsJ M ι ρ k) → HoldsJ M ι ρ j

variable {M : Model}

/-! ## 基本の補題 -/

theorem holdsJ_eqv {j k : Judgment} (h : j.eqv k = true) (ι : String → M.D) (ρ : String → M.W) :
    HoldsJ M ι ρ j ↔ HoldsJ M ι ρ k := by
  cases j <;> cases k <;> simp [Judgment.eqv] at h
  case holds.holds w a v b =>
    obtain ⟨rfl, hab⟩ := h
    exact holds_alphaEq hab ι [] (ρ w)
  case rel.rel w v w' v' =>
    obtain ⟨rfl, rfl⟩ := h
    exact Iff.rfl

theorem update_same {α : Type} (f : String → α) (n : String) (x : α) : update f n x n = x := by
  simp [update]

theorem update_other {α : Type} (f : String → α) {n m : String} (x : α) (h : m ≠ n) :
    update f n x m = f m := by
  simp [update, h]

theorem holdsJ_update_name (ι : String → M.D) (ρ : String → M.W) (n : String) (d : M.D) (j : Judgment)
    (h : n ∉ j.names) : HoldsJ M (update ι n d) ρ j ↔ HoldsJ M ι ρ j := by
  cases j with
  | holds w a => exact holds_update_fresh ι n d a h [] (ρ w)
  | rel w v => exact Iff.rfl

theorem holdsJ_update_world (ι : String → M.D) (ρ : String → M.W) (v : String) (x : M.W) (j : Judgment)
    (h : v ∉ j.worlds) : HoldsJ M ι (update ρ v x) j ↔ HoldsJ M ι ρ j := by
  cases j with
  | holds w a =>
    simp only [Judgment.worlds, List.mem_singleton] at h
    simp only [HoldsJ, update_other ρ x (Ne.symm h)]
  | rel w w' =>
    simp only [Judgment.worlds, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    simp only [HoldsJ, update_other ρ x (Ne.symm h.1), update_other ρ x (Ne.symm h.2)]

theorem premOK_append {ι : String → M.D} {ρ : String → M.W} {ps qs : List PremiseUse} :
    PremOK M ι ρ (ps ++ qs) ↔ PremOK M ι ρ ps ∧ PremOK M ι ρ qs := by
  simp only [PremOK, List.mem_append]
  exact ⟨fun h => ⟨fun q hq => h q (Or.inl hq), fun q hq => h q (Or.inr hq)⟩,
    fun h q hq => hq.elim (h.1 q) (h.2 q)⟩

theorem openOK_append {ι : String → M.D} {ρ : String → M.W} {hs gs : List (String × Judgment)} :
    OpenOK M ι ρ (hs ++ gs) ↔ OpenOK M ι ρ hs ∧ OpenOK M ι ρ gs := by
  simp only [OpenOK, List.mem_append]
  exact ⟨fun h => ⟨fun q hq => h q (Or.inl hq), fun q hq => h q (Or.inr hq)⟩,
    fun h q hq => hq.elim (h.1 q) (h.2 q)⟩

theorem premOK_flatMap {ι : String → M.D} {ρ : String → M.W} {cs : List Checked}
    (h : PremOK M ι ρ (cs.flatMap (·.premises))) : ∀ c ∈ cs, PremOK M ι ρ c.premises :=
  fun c hc q hq => h q (List.mem_flatMap.2 ⟨c, hc, hq⟩)

theorem openOK_flatMap {ι : String → M.D} {ρ : String → M.W} {cs : List Checked}
    (h : OpenOK M ι ρ (cs.flatMap (·.«open»))) : ∀ c ∈ cs, OpenOK M ι ρ c.«open» :=
  fun c hc e he => h e (List.mem_flatMap.2 ⟨c, hc, he⟩)

/-- `premise` の葉はいつも `@` にあるので、`@` と異なる世界の割り当てを変えても葉は変わらない。 -/
theorem premOK_update_world {ι : String → M.D} {ρ : String → M.W} {ps : List PremiseUse} (v : String) (x : M.W)
    (hv : v ≠ "@") : PremOK M ι (update ρ v x) ps ↔ PremOK M ι ρ ps := by
  simp only [PremOK, update_other ρ x (Ne.symm hv)]

theorem premOK_update_name {ι : String → M.D} {ρ : String → M.W} {ps : List PremiseUse} (n : String) (d : M.D)
    (hn : ∀ q ∈ ps, n ∉ q.formula.names) : PremOK M (update ι n d) ρ ps ↔ PremOK M ι ρ ps := by
  simp only [PremOK]
  exact ⟨fun h q hq => (holds_update_fresh ι n d _ (hn q hq) [] _).1 (h q hq),
    fun h q hq => (holds_update_fresh ι n d _ (hn q hq) [] _).2 (h q hq)⟩

theorem openOK_update_name {ι : String → M.D} {ρ : String → M.W} {hs : List (String × Judgment)} (n : String)
    (d : M.D) (hn : ∀ e ∈ hs, n ∉ e.2.names) : OpenOK M (update ι n d) ρ hs ↔ OpenOK M ι ρ hs := by
  simp only [OpenOK]
  exact ⟨fun h e he => (holdsJ_update_name ι ρ n d _ (hn e he)).1 (h e he),
    fun h e he => (holdsJ_update_name ι ρ n d _ (hn e he)).2 (h e he)⟩

theorem openOK_update_world {ι : String → M.D} {ρ : String → M.W} {hs : List (String × Judgment)} (v : String)
    (x : M.W) (hv : ∀ e ∈ hs, v ∉ e.2.worlds) : OpenOK M ι (update ρ v x) hs ↔ OpenOK M ι ρ hs := by
  simp only [OpenOK]
  exact ⟨fun h e he => (holdsJ_update_world ι ρ v x _ (hv e he)).1 (h e he),
    fun h e he => (holdsJ_update_world ι ρ v x _ (hv e he)).2 (h e he)⟩

theorem freshName_spec {a : String} {ns : List String} {hs : List (String × Judgment)} {ps : List PremiseUse}
    (h : freshName a ns hs ps = true) :
    a ∉ ns ∧ (∀ e ∈ hs, a ∉ e.2.names) ∧ (∀ q ∈ ps, a ∉ q.formula.names) := by
  simp only [freshName, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨?_, fun e he => ?_, fun q hq => ?_⟩
  · simpa using h1
  · simpa using h2 e he
  · simpa using h3 q hq

theorem freshWorld_spec {v : String} {ws : List String} {hs : List (String × Judgment)}
    (h : freshWorld v ws hs = true) : v ≠ "@" ∧ v ∉ ws ∧ (∀ e ∈ hs, v ∉ e.2.worlds) := by
  simp only [freshWorld, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨?_, ?_, fun e he => ?_⟩
  · simpa using h1
  · simpa using h2
  · simpa using h3 e he

/-! ## 仮定の解消 -/

theorem discharge_ok {p : String} {r : Rule} {hs ds rest : List (String × Judgment)}
    (h : discharge p r hs ds = .ok rest) :
    rest = restOpen hs (ds.map (·.1)) ∧ dischargeOk hs ds = true := by
  unfold discharge at h
  split at h
  · simp at h
  · split at h
    · simp at h; exact ⟨h.symm, ‹_›⟩
    · simp at h

theorem restOpen_sub {hs : List (String × Judgment)} {ls : List String} {e : String × Judgment}
    (h : e ∈ restOpen hs ls) : e ∈ hs := (List.mem_filter.1 h).1

/-- 残った仮定と、解消した仮定(規則が置く判断)が成り立てば、解消する前の仮定がすべて成り立つ。 -/
theorem openOK_of_discharge {ι : String → M.D} {ρ : String → M.W} {hs ds : List (String × Judgment)}
    (hd : dischargeOk hs ds = true) (hr : OpenOK M ι ρ (restOpen hs (ds.map (·.1))))
    (hds : ∀ x ∈ ds, HoldsJ M ι ρ x.2) : OpenOK M ι ρ hs := by
  intro e he
  by_cases hl : e.1 ∈ ds.map (·.1)
  · obtain ⟨x, hx, hxe⟩ := List.mem_map.1 hl
    simp only [dischargeOk, List.all_eq_true] at hd
    have := hd x hx e he
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at this
    rcases this with hne | heqv
    · exact absurd hxe.symm hne
    · exact (holdsJ_eqv heqv ι ρ).2 (hds x hx)
  · apply hr
    simp only [restOpen, List.mem_filter]
    exact ⟨he, by simpa using hl⟩

/-! ## 仮定を解消しない規則 -/

theorem inClass_refl {s : System} (hs : Rule.refl.allowedIn s = true) (hM : M.InClass s) : M.Reflexive := by
  cases s <;> simp_all [Rule.allowedIn, Model.InClass]

theorem inClass_trans {s : System} (hs : Rule.trans.allowedIn s = true) (hM : M.InClass s) : M.Transitive := by
  cases s <;> simp_all [Rule.allowedIn, Model.InClass]

theorem inClass_symm {s : System} (hs : Rule.sym.allowedIn s = true) (hM : M.InClass s) : M.Symmetric := by
  cases s <;> simp_all [Rule.allowedIn, Model.InClass]

theorem fitBotE_valid {s : System} {ks : List Judgment} {j : Judgment} (h : fitBotE ks j = some true) :
    LocalValid s ks j := by
  unfold fitBotE at h
  split at h
  · intro M _ ι ρ hk
    have := hk _ (List.mem_singleton_self _)
    simp [HoldsJ, Holds] at this
  · simp at h

theorem fitAndI_valid {s : System} {ks : List Judgment} {j : Judgment} (h : fitAndI ks j = some true) :
    LocalValid s ks j := by
  unfold fitAndI at h
  split at h
  · split at h
    · subst_vars
      simp only [Option.some.injEq] at h
      intro M _ ι ρ hk
      rw [holdsJ_eqv h]
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hk
      exact ⟨hk.1, hk.2⟩
    · simp at h
  · simp at h

theorem fitAndE1_valid {s : System} {ks : List Judgment} {j : Judgment} (h : fitAndE1 ks j = some true) :
    LocalValid s ks j := by
  unfold fitAndE1 at h
  split at h
  · simp only [Option.some.injEq] at h
    intro M _ ι ρ hk
    rw [holdsJ_eqv h]
    exact (hk _ (List.mem_singleton_self _)).1
  · simp at h

theorem fitAndE2_valid {s : System} {ks : List Judgment} {j : Judgment} (h : fitAndE2 ks j = some true) :
    LocalValid s ks j := by
  unfold fitAndE2 at h
  split at h
  · simp only [Option.some.injEq] at h
    intro M _ ι ρ hk
    rw [holdsJ_eqv h]
    exact (hk _ (List.mem_singleton_self _)).2
  · simp at h

theorem fitOrI1_valid {s : System} {ks : List Judgment} {j : Judgment} (h : fitOrI1 ks j = some true) :
    LocalValid s ks j := by
  unfold fitOrI1 at h
  split at h
  · simp only [Option.some.injEq, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, hab⟩ := h
    intro M _ ι ρ hk
    exact Or.inl ((holds_alphaEq hab ι [] _).1 (hk _ (List.mem_singleton_self _)))
  · simp at h
  · simp at h

theorem fitOrI2_valid {s : System} {ks : List Judgment} {j : Judgment} (h : fitOrI2 ks j = some true) :
    LocalValid s ks j := by
  unfold fitOrI2 at h
  split at h
  · simp only [Option.some.injEq, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, hab⟩ := h
    intro M _ ι ρ hk
    exact Or.inr ((holds_alphaEq hab ι [] _).1 (hk _ (List.mem_singleton_self _)))
  · simp at h
  · simp at h

theorem fitImpE_valid {s : System} {ks : List Judgment} {j : Judgment} (h : fitImpE ks j = some true) :
    LocalValid s ks j := by
  unfold fitImpE at h
  split at h
  · split at h
    · rename_i hc
      obtain ⟨rfl, haa⟩ := hc
      simp only [Option.some.injEq] at h
      intro M _ ι ρ hk
      rw [holdsJ_eqv h]
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hk
      exact hk.1 ((holds_alphaEq haa ι [] _).2 hk.2)
    · simp at h
  · simp at h

theorem fitForallE_valid {s : System} {t : String} {ks : List Judgment} {j : Judgment}
    (h : fitForallE t ks j = some true) : LocalValid s ks j := by
  unfold fitForallE at h
  split at h
  · simp only [Option.some.injEq] at h
    intro M _ ι ρ hk
    rw [holdsJ_eqv h]
    exact (holds_instantiate ι _ _ t).2 ((hk _ (List.mem_singleton_self _)) (ι t))
  · simp at h

theorem fitExistsI_valid {s : System} {t : String} {ks : List Judgment} {j : Judgment}
    (h : fitExistsI t ks j = some true) : LocalValid s ks j := by
  unfold fitExistsI at h
  split at h
  · simp only [Option.some.injEq, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, hab⟩ := h
    intro M _ ι ρ hk
    exact ⟨ι t, (holds_instantiate ι _ _ t).1 ((holds_alphaEq hab ι [] _).1 (hk _ (List.mem_singleton_self _)))⟩
  · simp at h
  · simp at h

theorem fitBoxE_valid {s : System} {ks : List Judgment} {j : Judgment} (h : fitBoxE ks j = some true) :
    LocalValid s ks j := by
  unfold fitBoxE at h
  split at h
  · split at h
    · subst_vars
      simp only [Option.some.injEq] at h
      intro M _ ι ρ hk
      rw [holdsJ_eqv h]
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hk
      exact hk.1 _ hk.2
    · simp at h
  · simp at h

theorem fitDiaI_valid {s : System} {ks : List Judgment} {j : Judgment} (h : fitDiaI ks j = some true) :
    LocalValid s ks j := by
  unfold fitDiaI at h
  split at h
  · split at h
    · subst_vars
      simp only [Option.some.injEq] at h
      intro M _ ι ρ hk
      rw [holdsJ_eqv h]
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hk
      exact ⟨_, hk.2, hk.1⟩
    · simp at h
  · simp at h

theorem fitRefl_valid {s : System} (hs : Rule.refl.allowedIn s = true) {ks : List Judgment} {j : Judgment}
    (h : fitRefl ks j = some true) : LocalValid s ks j := by
  unfold fitRefl at h
  split at h
  · simp only [Option.some.injEq, beq_iff_eq] at h
    subst h
    intro M hM ι ρ _
    exact inClass_refl hs hM _
  · simp at h
  · simp at h

theorem fitTrans_valid {s : System} (hs : Rule.trans.allowedIn s = true) {ks : List Judgment} {j : Judgment}
    (h : fitTrans ks j = some true) : LocalValid s ks j := by
  unfold fitTrans at h
  split at h
  · split at h
    · subst_vars
      simp only [Option.some.injEq] at h
      intro M hM ι ρ hk
      rw [holdsJ_eqv h]
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hk
      exact inClass_trans hs hM _ _ _ hk.1 hk.2
    · simp at h
  · simp at h

theorem fitSym_valid {s : System} (hs : Rule.sym.allowedIn s = true) {ks : List Judgment} {j : Judgment}
    (h : fitSym ks j = some true) : LocalValid s ks j := by
  unfold fitSym at h
  split at h
  · simp only [Option.some.injEq] at h
    intro M hM ι ρ hk
    rw [holdsJ_eqv h]
    exact inClass_symm hs hM _ _ (hk _ (List.mem_singleton_self _))
  · simp at h

theorem simpleStep_sound {s : System} {p : String} {r : Rule} {fit : Option Bool} {j : Judgment}
    {cs : List Checked} {c : Checked} (h : simpleStep p r fit j cs = .ok c)
    (hv : fit = some true → LocalValid s (concls cs) j) (hs : ∀ c' ∈ cs, c'.Sound s) : c.Sound s := by
  unfold simpleStep at h
  split at h
  · simp at h
  · simp at h
  · simp only [Except.ok.injEq] at h
    subst h
    intro M hM ι ρ hp ho
    apply hv rfl M hM ι ρ
    intro k hk
    obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hk
    exact hs c' hc' M hM ι ρ (premOK_flatMap hp c' hc') (openOK_flatMap ho c' hc')

/-! ## 仮定を置く規則と、葉 -/

variable {s : System} {p : String} {d : DNode} {j : Judgment} {cs : List Checked} {c : Checked}

theorem stepHyp_sound (h : stepHyp p d j cs = .ok c) : c.Sound s := by
  unfold stepHyp at h
  split at h
  · simp at h
  · split at h
    · simp only [Except.ok.injEq] at h; subst h
      intro M _ ι ρ _ ho
      exact ho _ (List.mem_singleton_self _)
    · simp at h

theorem stepPremise_sound (h : stepPremise p d j cs = .ok c) : c.Sound s := by
  unfold stepPremise at h
  split at h
  · split at h
    · split at h
      · simp only [Except.ok.injEq] at h; subst h; subst_vars
        intro M _ ι ρ hp _
        exact hp _ (List.mem_singleton_self _)
      · simp at h
    · simp at h
  · simp at h

theorem stepImpI_sound (h : stepImpI p d j cs = .ok c) (hs : ∀ c' ∈ cs, c'.Sound s) : c.Sound s := by
  unfold stepImpI at h
  split at h
  · rename_i c1
    split at h
    · rename_i w b' hc1
      split at h
      · rename_i w2 a b
        split at h
        · rename_i hcond
          obtain ⟨rfl, hbb⟩ := hcond
          split at h
          · split at h
            · rename_i rest hd
              simp only [Except.ok.injEq] at h; subst h
              obtain ⟨rfl, hok⟩ := discharge_ok hd
              intro M hM ι ρ hp ho
              dsimp only [HoldsJ, Holds]
              intro ha
              have h1 := hs c1 (List.mem_singleton_self _) M hM ι ρ hp
                (openOK_of_discharge hok ho (by
                  intro x hx; obtain ⟨l, _, rfl⟩ := List.mem_map.1 hx; exact ha))
              rw [hc1] at h1
              exact (holds_alphaEq hbb ι [] _).1 h1
            · simp at h
          · simp at h
        · simp at h
      · simp at h
    · simp at h
  · simp at h

theorem stepRaa_sound (h : stepRaa p d j cs = .ok c) (hs : ∀ c' ∈ cs, c'.Sound s) : c.Sound s := by
  unfold stepRaa at h
  split at h
  · rename_i c1
    split at h
    · rename_i v hc1
      split at h
      · rename_i w a
        split at h
        · split at h
          · rename_i rest hd
            simp only [Except.ok.injEq] at h; subst h
            obtain ⟨rfl, hok⟩ := discharge_ok hd
            intro M hM ι ρ hp ho
            dsimp only [HoldsJ]
            apply Classical.byContradiction
            intro hna
            have h1 := hs c1 (List.mem_singleton_self _) M hM ι ρ hp
              (openOK_of_discharge hok ho (by
                intro x hx; obtain ⟨l, _, rfl⟩ := List.mem_map.1 hx; exact hna))
            rw [hc1] at h1
            exact h1
          · simp at h
        · simp at h
      · simp at h
    · simp at h
  · simp at h

theorem stepOrE_sound (h : stepOrE p d j cs = .ok c) (hs : ∀ c' ∈ cs, c'.Sound s) : c.Sound s := by
  unfold stepOrE at h
  split at h
  · simp at h
  · split at h
    · rename_i c0 c1 c2
      split at h
      · rename_i w a b hc0
        split at h
        · rename_i hcond
          split at h
          · rename_i rest1 hd1
            split at h
            · rename_i rest2 hd2
              simp only [Except.ok.injEq] at h; subst h
              obtain ⟨rfl, hok1⟩ := discharge_ok hd1
              obtain ⟨rfl, hok2⟩ := discharge_ok hd2
              intro M hM ι ρ hp ho
              simp only [premOK_append] at hp
              simp only [openOK_append] at ho
              have h0 := hs c0 (by simp) M hM ι ρ hp.1.1 ho.1.1
              rw [hc0] at h0
              rcases h0 with ha | hb
              · have := hs c1 (by simp) M hM ι ρ hp.1.2 (openOK_of_discharge hok1 ho.1.2 (by
                  intro x hx; rw [List.mem_singleton] at hx; subst hx; exact ha))
                exact (holdsJ_eqv hcond.1 ι ρ).1 this
              · have := hs c2 (by simp) M hM ι ρ hp.2 (openOK_of_discharge hok2 ho.2 (by
                  intro x hx; rw [List.mem_singleton] at hx; subst hx; exact hb))
                exact (holdsJ_eqv hcond.2 ι ρ).1 this
            · simp at h
          · simp at h
        · simp at h
      · simp at h
    · simp at h
  · simp at h

/-! ## 固有変数の規則 -/

theorem stepForallI_sound (h : stepForallI p d j cs = .ok c) (hs : ∀ c' ∈ cs, c'.Sound s) : c.Sound s := by
  unfold stepForallI at h
  split at h
  · simp at h
  · rename_i a _
    split at h
    · rename_i c1
      split at h
      · rename_i w b' hc1
        split at h
        · rename_i w2 x body
          split at h
          · rename_i hcond
            obtain ⟨rfl, hbb⟩ := hcond
            split at h
            · rename_i hfr
              simp only [Except.ok.injEq] at h; subst h
              obtain ⟨hnb, hno, hnp⟩ := freshName_spec hfr
              intro M hM ι ρ hp ho
              dsimp only [HoldsJ, Holds]
              intro dd
              have h1 := hs c1 (List.mem_singleton_self _) M hM (update ι a dd) ρ
                ((premOK_update_name a dd hnp).2 hp) ((openOK_update_name a dd hno).2 ho)
              rw [hc1] at h1
              have h2 := (holds_alphaEq hbb _ [] _).1 h1
              rw [holds_instantiate, update_same] at h2
              exact (holds_update_fresh ι a dd body hnb [dd] _).1 h2
            · simp at h
          · simp at h
        · simp at h
      · simp at h
    · simp at h

theorem stepExistsE_sound (h : stepExistsE p d j cs = .ok c) (hs : ∀ c' ∈ cs, c'.Sound s) : c.Sound s := by
  unfold stepExistsE at h
  split at h
  · simp at h
  · rename_i a _
    split at h
    · simp at h
    · split at h
      · rename_i c0 c1
        split at h
        · rename_i w x body hc0
          split at h
          · rename_i hceq
            split at h
            · rename_i rest hd
              split at h
              · rename_i hfr
                simp only [Except.ok.injEq] at h; subst h
                obtain ⟨rfl, hok⟩ := discharge_ok hd
                obtain ⟨hnbj, hno, hnp⟩ := freshName_spec hfr
                simp only [List.mem_append, not_or] at hnbj
                intro M hM ι ρ hp ho
                simp only [premOK_append] at hp
                simp only [openOK_append] at ho
                have h0 := hs c0 (by simp) M hM ι ρ hp.1 ho.1
                rw [hc0] at h0
                obtain ⟨dd, hdd⟩ := h0
                have h1 := hs c1 (by simp) M hM (update ι a dd) ρ ((premOK_update_name a dd hnp).2 hp.2)
                  (openOK_of_discharge hok ((openOK_update_name a dd hno).2 ho.2) (by
                    intro y hy; rw [List.mem_singleton] at hy; subst hy
                    show Holds M (update ι a dd) [] (ρ w) (body.instantiate a)
                    rw [holds_instantiate, update_same]
                    exact (holds_update_fresh ι a dd body hnbj.1 [dd] _).2 hdd))
                have h2 := (holdsJ_eqv hceq _ ρ).1 h1
                exact (holdsJ_update_name ι ρ a dd j hnbj.2).1 h2
              · simp at h
            · simp at h
          · simp at h
        · simp at h
      · simp at h
    · simp at h

/-! ## 新しい世界の規則 -/

theorem stepBoxI_sound (h : stepBoxI p d j cs = .ok c) (hs : ∀ c' ∈ cs, c'.Sound s) : c.Sound s := by
  unfold stepBoxI at h
  split at h
  · simp at h
  · rename_i v _
    split at h
    · simp at h
    · split at h
      · rename_i c1
        split at h
        · rename_i v' a' hc1
          split at h
          · rename_i w a
            split at h
            · rename_i hcond
              split at h
              · rename_i rest hd
                split at h
                · rename_i hfr
                  simp only [Except.ok.injEq] at h; subst h
                  obtain ⟨hvv, haa⟩ := hcond
                  obtain ⟨rfl, hok⟩ := discharge_ok hd
                  obtain ⟨hva, hvw, hvo⟩ := freshWorld_spec hfr
                  have hwv : w ≠ v := fun e => hvw (by simp [e])
                  intro M hM ι ρ hp ho
                  dsimp only [HoldsJ, Holds]
                  intro x hx
                  have h1 := hs c1 (List.mem_singleton_self _) M hM ι (update ρ v x)
                    ((premOK_update_world v x hva).2 hp)
                    (openOK_of_discharge hok ((openOK_update_world v x hvo).2 ho) (by
                      intro y hy; rw [List.mem_singleton] at hy; subst hy
                      show M.R (update ρ v x w) (update ρ v x v)
                      rw [update_same, update_other ρ x hwv]; exact hx))
                  rw [hc1, hvv] at h1
                  have h2 : Holds M ι [] (update ρ v x v) a' := h1
                  rw [update_same] at h2
                  exact (holds_alphaEq haa ι [] x).1 h2
                · simp at h
              · simp at h
            · simp at h
          · simp at h
        · simp at h
      · simp at h
    · simp at h

theorem stepDiaE_sound (h : stepDiaE p d j cs = .ok c) (hs : ∀ c' ∈ cs, c'.Sound s) : c.Sound s := by
  unfold stepDiaE at h
  split at h
  · simp at h
  · rename_i v _
    split at h
    · simp at h
    · split at h
      · rename_i c0 c1
        split at h
        · rename_i w a hc0
          split at h
          · rename_i hceq
            split at h
            · rename_i rest hd
              split at h
              · rename_i hfr
                simp only [Except.ok.injEq] at h; subst h
                obtain ⟨rfl, hok⟩ := discharge_ok hd
                obtain ⟨hva, hvw, hvo⟩ := freshWorld_spec hfr
                simp only [List.mem_cons, not_or] at hvw
                intro M hM ι ρ hp ho
                simp only [premOK_append] at hp
                simp only [openOK_append] at ho
                have h0 := hs c0 (by simp) M hM ι ρ hp.1 ho.1
                rw [hc0] at h0
                obtain ⟨x, hx, hax⟩ := h0
                have h1 := hs c1 (by simp) M hM ι (update ρ v x) ((premOK_update_world v x hva).2 hp.2)
                  (openOK_of_discharge hok ((openOK_update_world v x hvo).2 ho.2) (by
                    intro y hy
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
                    rcases hy with rfl | rfl
                    · show M.R (update ρ v x w) (update ρ v x v)
                      rw [update_same, update_other ρ x (Ne.symm hvw.1)]; exact hx
                    · show Holds M ι [] (update ρ v x v) a
                      rw [update_same]; exact hax))
                have h2 := (holdsJ_eqv hceq ι _).1 h1
                exact (holdsJ_update_world ι ρ v x j hvw.2).1 h2
              · simp at h
            · simp at h
          · simp at h
        · simp at h
      · simp at h
    · simp at h

/-! ## 段と木 -/

theorem stepRule_sound (hal : d.rule.allowedIn s = true) (h : stepRule p d j cs = .ok c)
    (hs : ∀ c' ∈ cs, c'.Sound s) : c.Sound s := by
  unfold stepRule at h
  split at h
  next => exact stepHyp_sound h
  next => exact stepPremise_sound h
  next => exact simpleStep_sound h fitBotE_valid hs
  next => exact simpleStep_sound h fitAndI_valid hs
  next => exact simpleStep_sound h fitAndE1_valid hs
  next => exact simpleStep_sound h fitAndE2_valid hs
  next => exact simpleStep_sound h fitOrI1_valid hs
  next => exact simpleStep_sound h fitOrI2_valid hs
  next => exact stepOrE_sound h hs
  next => exact stepImpI_sound h hs
  next => exact simpleStep_sound h fitImpE_valid hs
  next => exact stepRaa_sound h hs
  next => exact stepForallI_sound h hs
  next =>
    split at h
    · exact simpleStep_sound h fitForallE_valid hs
    · simp at h
  next =>
    split at h
    · exact simpleStep_sound h fitExistsI_valid hs
    · simp at h
  next => exact stepExistsE_sound h hs
  next => exact stepBoxI_sound h hs
  next => exact simpleStep_sound h fitBoxE_valid hs
  next => exact simpleStep_sound h fitDiaI_valid hs
  next => exact stepDiaE_sound h hs
  next hr => rw [hr] at hal; exact simpleStep_sound h (fitRefl_valid hal) hs
  next hr => rw [hr] at hal; exact simpleStep_sound h (fitTrans_valid hal) hs
  next hr => rw [hr] at hal; exact simpleStep_sound h (fitSym_valid hal) hs

theorem step_sound (h : step s p d cs = .ok c) (hs : ∀ c' ∈ cs, c'.Sound s) : c.Sound s := by
  unfold step at h
  split at h
  · rename_i hal
    split at h
    · exact stepRule_sound hal h hs
    · simp at h
  · simp at h

mutual
theorem checkNode_sound (s : System) (p : String) (d : DNode) (c : Checked)
    (h : checkNode s p d = .ok c) : c.Sound s := by
  match d with
  | ⟨r, st, kids, l, ds, f, t⟩ =>
    unfold checkNode at h
    split at h
    · rename_i cs hk
      exact step_sound h (checkKids_sound s p 0 kids cs hk)
    · simp at h
theorem checkKids_sound (s : System) (p : String) (i : Nat) (ds : List DNode) (cs : List Checked)
    (h : checkKids s p i ds = .ok cs) : ∀ c ∈ cs, c.Sound s := by
  match ds with
  | [] =>
    unfold checkKids at h
    simp only [Except.ok.injEq] at h; subst h
    intro c hc; simp at hc
  | k :: ks =>
    unfold checkKids at h
    split at h
    · rename_i c0 hc0
      split at h
      · rename_i cs' hcs
        simp only [Except.ok.injEq] at h; subst h
        intro c hc
        rcases List.mem_cons.1 hc with rfl | hc
        · exact checkNode_sound s _ k c hc0
        · exact checkKids_sound s p (i + 1) ks cs' hcs c hc
      · simp at h
    · simp at h
end

/-- 検査器の健全性。検査に通った導出(`checkDerivation s d = .ok c`)について、体系 `s` のクラスに入る
すべての Kripke モデル `M`(定義域一定)、パラメータのすべての解釈 `ι`、世界の名前のすべての割り当て `ρ` で、
`premise` の葉の式がすべて `@` の世界 `ρ "@"` で成り立ち、解消されていない仮定がすべて成り立てば、結論が成り立つ。
(通った導出では、解消されていない仮定は残らない。) -/
theorem checkDerivation_sound {s : System} {d : DNode} {c : Checked} (h : checkDerivation s d = .ok c) :
    ∀ (M : Model), M.InClass s → ∀ (ι : String → M.D) (ρ : String → M.W),
      (∀ p ∈ c.premises, Holds M ι [] (ρ "@") p.formula) →
      (∀ j ∈ c.«open».map (·.2), HoldsJ M ι ρ j) →
      HoldsJ M ι ρ c.concl := by
  unfold checkDerivation at h
  split at h
  · simp at h
  · rename_i c0 hc0
    split at h
    · simp only [Except.ok.injEq] at h; subst h
      intro M hM ι ρ hp ho
      exact checkNode_sound s "0" d _ hc0 M hM ι ρ hp (fun e he => ho e.2 (List.mem_map.2 ⟨e, he, rfl⟩))
    · simp at h

/-- 検査に通った導出には、解消されていない仮定が残らない。 -/
theorem checkDerivation_open {s : System} {d : DNode} {c : Checked} (h : checkDerivation s d = .ok c) :
    c.«open» = [] := by
  unfold checkDerivation at h
  split at h
  · simp at h
  · split at h
    · simp only [Except.ok.injEq] at h; subst h; assumption
    · simp at h

end CatdocArgue.Modal
