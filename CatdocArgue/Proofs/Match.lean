import CatdocArgue.Verify.Match
import CatdocArgue.Proofs.Image

/-! # 照らし合わせの検査が定義どおりであることの証明

- `matchErrors_eq_nil_iff`:誤りがないのは、対応が生成元の上で関手の条件(`MatchLaws`)を満たすとき、
  そのときに限る。
- `matchErrors_sound`:返す誤りには、どれも、その誤りが指す違反(`MatchViolates`)がある。
- `mem_missingRoles_iff`、`mem_missingArrows_iff`:欠けている部分として返すのは、ちょうど、型にあって
  対応させていない役割と射。 -/

namespace CatdocArgue

theorem arrowById_eq_none_iff {s : Scheme} {f : String} : s.arrowById f = none ↔ f ∉ s.arrowIds := by
  simp [Scheme.arrowById, Scheme.arrowIds, List.find?_eq_none]

theorem mem_arrowIds_of_arrowById {s : Scheme} {f : String} {sa : SArrow}
    (h : s.arrowById f = some sa) : f ∈ s.arrowIds :=
  Classical.byContradiction fun hn => by
    rw [← arrowById_eq_none_iff, h] at hn
    contradiction

theorem roleErrorsOf_eq_nil_iff {a : Argument} {m : SchemeMatch} {s : Scheme} {r c : String} :
    roleErrorsOf a m s r c = [] ↔
      r ∈ s.roleIds ∧ ∃ cl, a.claimById c = some cl ∧ ∀ k, s.roleConstraint r = some k → cl.role = k := by
  unfold roleErrorsOf
  by_cases hr : r ∈ s.roleIds
  · simp only [hr, not_true_eq_false, ↓reduceIte, true_and]
    cases hc : a.claimById c with
    | none => simp
    | some cl =>
      cases hk : s.roleConstraint r with
      | none => simp
      | some k => by_cases hck : cl.role = k <;> simp [hck]
  · simp [hr]

theorem arrowImageErrors_eq_nil_iff {a : Argument} {m : SchemeMatch} {f : String} {sa : SArrow}
    {t : Tree} :
    arrowImageErrors a m f sa t = [] ↔
      ImageOK a (m.inputs sa) (m.output sa) t ∧
        ∀ d ∈ sa.discharges, d ∈ m.roleKeys → m.img d ∈ t.discharged a := by
  unfold arrowImageErrors
  rw [List.append_eq_nil_iff, List.map_eq_nil_iff, List.map_eq_nil_iff, imageErrors_eq_nil_iff,
    List.filter_eq_nil_iff]
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, Decidable.not_not, forall_exists_index,
    and_imp]
  exact and_congr_right fun _ =>
    ⟨fun h d hd hk => h _ d hd hk rfl, fun h _ d hd hk he => he ▸ h d hd hk⟩

theorem arrowErrorsOf_eq_nil_iff {a : Argument} {m : SchemeMatch} {s : Scheme} {f : String} {t : Tree} :
    arrowErrorsOf a m s f t = [] ↔
      f ∈ s.arrowIds ∧ ∀ sa, s.arrowById f = some sa →
        (∀ r ∈ sa.endpoints, r ∈ m.roleKeys) ∧
        ImageOK a (m.inputs sa) (m.output sa) t ∧
          ∀ d ∈ sa.discharges, d ∈ m.roleKeys → m.img d ∈ t.discharged a := by
  unfold arrowErrorsOf
  cases h : s.arrowById f with
  | none =>
    simp only [reduceCtorEq, false_iff, not_and]
    intro hf
    exact absurd hf (arrowById_eq_none_iff.mp h)
  | some sa =>
    simp only [mem_arrowIds_of_arrowById h, true_and, Option.some.injEq, forall_eq']
    have hfl : sa.endpoints.filter (· ∉ m.roleKeys) = [] ↔ ∀ r ∈ sa.endpoints, r ∈ m.roleKeys := by
      simp [List.filter_eq_nil_iff]
    split
    · rename_i heq
      rw [arrowImageErrors_eq_nil_iff]
      exact ⟨fun h' => ⟨hfl.mp heq, h'⟩, fun h' => h'.2⟩
    · rename_i heq
      constructor
      · intro hus
        rw [List.map_eq_nil_iff] at hus
        exact absurd hus heq
      · rintro ⟨hr, -⟩
        exact absurd (hfl.mpr hr) heq

theorem eraseDups_eq_nil_iff {l : List MError} : l.eraseDups = [] ↔ l = [] := by
  rw [List.eq_nil_iff_forall_not_mem, List.eq_nil_iff_forall_not_mem]
  simp only [List.mem_eraseDups]

/-- 誤りがないのは、対応が生成元の上で関手の条件を満たすとき、そのときに限る。 -/
theorem matchErrors_eq_nil_iff {a : Argument} {m : SchemeMatch} : matchErrors a m = [] ↔ MatchLaws a m := by
  unfold matchErrors MatchLaws
  rw [eraseDups_eq_nil_iff]
  cases hs : findScheme m.scheme with
  | none => simp
  | some s =>
    simp only [Option.some.injEq, exists_eq_left', List.append_eq_nil_iff, List.flatMap_eq_nil_iff,
      roleErrorsOf_eq_nil_iff, arrowErrorsOf_eq_nil_iff, SchemeMatch.roleKeys, SchemeMatch.arrowKeys,
      List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    constructor
    · rintro ⟨hr, ha⟩
      exact ⟨fun p hp => (hr p hp).1, fun p hp => (ha p hp).1, fun p hp => (hr p hp).2,
        fun p hp => (ha p hp).2⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨fun p hp => ⟨h1 p hp, h3 p hp⟩, fun p hp => ⟨h2 p hp, h4 p hp⟩⟩

theorem roleErrorsOf_sound {a : Argument} {m : SchemeMatch} {s : Scheme} {r c : String} {e : MError}
    (hs : findScheme m.scheme = some s) (hp : (r, c) ∈ m.roles) (he : e ∈ roleErrorsOf a m s r c) :
    MatchViolates a m e := by
  have hk : r ∈ m.roleKeys := List.mem_map.mpr ⟨_, hp, rfl⟩
  unfold roleErrorsOf at he
  by_cases hr : r ∈ s.roleIds
  · simp only [hr, not_true_eq_false, ↓reduceIte] at he
    cases hc : a.claimById c with
    | none =>
      simp only [hc, List.mem_singleton] at he
      subst he
      exact ⟨rfl, hp, hc⟩
    | some cl =>
      simp only [hc] at he
      cases hkd : s.roleConstraint r with
      | none => simp [hkd] at he
      | some k =>
        simp only [hkd] at he
        by_cases hck : cl.role = k
        · simp [hck] at he
        · simp only [hck, ↓reduceIte, List.mem_singleton] at he
          subst he
          exact ⟨rfl, hp, ⟨s, hs, hkd⟩, cl, hc, hck⟩
  · simp only [hr, not_false_eq_true, ↓reduceIte, List.mem_singleton] at he
    subst he
    exact ⟨rfl, hk, s, hs, rfl, hr⟩

theorem arrowErrorsOf_sound {a : Argument} {m : SchemeMatch} {s : Scheme} {f : String} {t : Tree}
    {e : MError} (hs : findScheme m.scheme = some s) (hp : (f, t) ∈ m.arrows)
    (he : e ∈ arrowErrorsOf a m s f t) : MatchViolates a m e := by
  have hk : f ∈ m.arrowKeys := List.mem_map.mpr ⟨_, hp, rfl⟩
  unfold arrowErrorsOf at he
  cases hsa : s.arrowById f with
  | none =>
    simp only [hsa, List.mem_singleton] at he
    subst he
    exact ⟨rfl, hk, s, hs, rfl, arrowById_eq_none_iff.mp hsa⟩
  | some sa =>
    simp only [hsa] at he
    split at he
    · unfold arrowImageErrors at he
      rcases List.mem_append.mp he with he | he
      · obtain ⟨ie, hie, rfl⟩ := List.mem_map.mp he
        refine ⟨rfl, t, hp, s, sa, hs, hsa, fun hok => ?_⟩
        rw [← imageErrors_eq_nil_iff] at hok
        rw [hok] at hie
        simp at hie
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
        rw [List.mem_filter] at hc
        obtain ⟨hc, hnd⟩ := hc
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
        rw [List.mem_filter] at hd
        exact ⟨rfl, t, hp, s, sa, hs, hsa, d, hd.1, by simpa using hd.2, rfl, by simpa using hnd⟩
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
      rw [List.mem_filter] at hr
      exact ⟨rfl, hk, s, sa, hs, hsa, hr.1, by simpa using hr.2⟩

/-- 返す誤りには、どれも、その誤りが指す違反がある。 -/
theorem matchErrors_sound {a : Argument} {m : SchemeMatch} {e : MError} :
    e ∈ matchErrors a m → MatchViolates a m e := by
  unfold matchErrors
  rw [List.mem_eraseDups]
  cases hs : findScheme m.scheme with
  | none =>
    simp only [List.mem_singleton]
    rintro rfl
    exact ⟨rfl, rfl, hs⟩
  | some s =>
    simp only [List.mem_append, List.mem_flatMap]
    rintro (⟨p, hp, he⟩ | ⟨p, hp, he⟩)
    · exact roleErrorsOf_sound hs hp he
    · exact arrowErrorsOf_sound hs hp he

/-- 欠けている役割として返すのは、ちょうど、型にあって対応させていない役割。 -/
theorem mem_missingRoles_iff {s : Scheme} {m : SchemeMatch} {r : String} :
    r ∈ missingRoles s m ↔ r ∈ s.roles.map (·.id) ∧ r ∉ m.roles.map (·.1) := by
  simp only [missingRoles, List.mem_filter, decide_eq_true_eq]

/-- 欠けている射として返すのは、ちょうど、型にあって対応させていない射。 -/
theorem mem_missingArrows_iff {s : Scheme} {m : SchemeMatch} {f : String} :
    f ∈ missingArrows s m ↔ f ∈ s.arrows.map (·.id) ∧ f ∉ m.arrows.map (·.1) := by
  simp only [missingArrows, List.mem_filter, decide_eq_true_eq]

end CatdocArgue
