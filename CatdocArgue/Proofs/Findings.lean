import CatdocArgue.Verify.Findings
import CatdocArgue.Proofs.Reach

/-! # 構造の抜け漏れの計算が定義どおりであることの証明

各項目について、返したものが定義を満たすこと(健全性)と、定義を満たすものを漏らさず返すこと(完全性)を
`mem_*_iff` の形で示し、出力に重複がないこと(`*_nodup`)を示す。

`circular` は、主張 `c` から支えをたどって着く主張の集まり(`reachableFrom`)を飽和で計算する。
集まりは支えの結論の中にあり、重複がないので、上限 `(支えの数) + 1` までに新しいものが出なくなる。 -/

namespace CatdocArgue

/-! ## `firstOcc` -/

theorem mem_firstOcc {x : String} : ∀ {l : List String}, x ∈ firstOcc l ↔ x ∈ l
  | [] => by simp [firstOcc]
  | y :: ys => by
    simp only [firstOcc, List.mem_cons, List.mem_filter, mem_firstOcc]
    by_cases h : x = y <;> simp [h]

theorem nodup_firstOcc : ∀ l : List String, (firstOcc l).Nodup
  | [] => by simp [firstOcc]
  | y :: ys => by
    simp only [firstOcc]
    refine List.nodup_cons.mpr ⟨by simp, (nodup_firstOcc ys).filter _⟩

/-! ## 根拠のない主張、応答のない反論、結論だけを攻める応答 -/

theorem mem_ungrounded_iff {a : Argument} {v : View} {c : String} :
    c ∈ ungrounded a v ↔ Ungrounded a v c := by
  simp only [ungrounded, mem_firstOcc, List.mem_map, List.mem_filter, Ungrounded]
  constructor
  · rintro ⟨cl, ⟨hcl, hp⟩, rfl⟩
    simp only [decide_eq_true_eq] at hp
    exact ⟨cl, hcl, rfl, hp⟩
  · rintro ⟨cl, hcl, rfl, hp⟩
    exact ⟨cl, ⟨hcl, by simpa using hp⟩, rfl⟩

theorem ungrounded_nodup (a : Argument) (v : View) : (ungrounded a v).Nodup := nodup_firstOcc _

theorem mem_unanswered_iff {a : Argument} {v : View} {o : String} :
    o ∈ unanswered a v ↔ Unanswered a v o := by
  simp only [unanswered, mem_firstOcc, List.mem_map, List.mem_filter, Unanswered]
  constructor
  · rintro ⟨x, ⟨hx, hp⟩, rfl⟩
    simp only [decide_eq_true_eq] at hp
    exact ⟨x, hx, rfl, hp⟩
  · rintro ⟨x, hx, rfl, hp⟩
    exact ⟨x, ⟨hx, by simpa using hp⟩, rfl⟩

theorem unanswered_nodup (a : Argument) (v : View) : (unanswered a v).Nodup := nodup_firstOcc _

theorem mem_conclusionOnly_iff {a : Argument} {v : View} {r : String} :
    r ∈ conclusionOnly a v ↔ ConclusionOnly a v r := by
  simp only [conclusionOnly, mem_firstOcc, List.mem_map, List.mem_filter, ConclusionOnly]
  constructor
  · rintro ⟨x, ⟨hx, hp⟩, rfl⟩
    exact ⟨x, hx, rfl, by simpa using hp⟩
  · rintro ⟨x, hx, rfl, hp⟩
    exact ⟨x, ⟨hx, by simpa using hp⟩, rfl⟩

theorem conclusionOnly_nodup (a : Argument) (v : View) : (conclusionOnly a v).Nodup :=
  nodup_firstOcc _

/-! ## 論点先取 -/

namespace Argument

theorem mem_succs {a : Argument} {v : View} {x y : String} : y ∈ a.succs v x ↔ Edge a v x y := by
  simp only [succs, List.mem_map, List.mem_filter, Edge, decide_eq_true_eq]
  constructor
  · rintro ⟨s, ⟨hs, hx⟩, rfl⟩; exact ⟨s, hs, hx, rfl⟩
  · rintro ⟨s, hs, hx, rfl⟩; exact ⟨s, ⟨hs, hx⟩, rfl⟩

theorem succs_sub {a : Argument} {v : View} {x y : String} (h : y ∈ a.succs v x) :
    y ∈ a.conclusions v := by
  obtain ⟨s, hs, -, rfl⟩ := mem_succs.mp h
  exact List.mem_map_of_mem hs

theorem closure_sound {a : Argument} {v : View} {c : String} :
    ∀ (n : Nat) (T : List String), (∀ y ∈ T, Relation.TransGen (Edge a v) c y) →
      ∀ y ∈ a.closure v n T, Relation.TransGen (Edge a v) c y
  | 0, T, hT => by simpa [closure] using hT
  | n + 1, T, hT => by
    simp only [closure]
    split
    · exact hT
    · apply closure_sound n
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact hT y hy
      · obtain ⟨x, hx, hxy⟩ := List.mem_flatMap.mp (List.mem_filter.mp (mem_firstOcc.mp hy)).1
        exact .tail (hT x hx) (mem_succs.mp hxy)

theorem closure_closed {a : Argument} {v : View} :
    ∀ (n : Nat) (T : List String), T.Nodup → (∀ x ∈ T, x ∈ a.conclusions v) →
      (a.conclusions v).length < T.length + n →
      (∀ x ∈ a.closure v n T, ∀ y ∈ a.succs v x, y ∈ a.closure v n T) ∧
        (∀ x ∈ T, x ∈ a.closure v n T)
  | 0, T, hnd, hsub, hlen => by
    have := List.Nodup.length_le_of_subset hnd hsub
    omega
  | n + 1, T, hnd, hsub, hlen => by
    simp only [closure]
    split
    · next hnew =>
      refine ⟨fun x hx y hy => Classical.byContradiction fun hn => ?_, fun _ h => h⟩
      have : y ∈ firstOcc ((T.flatMap (a.succs v)).filter (· ∉ T)) :=
        mem_firstOcc.mpr (List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨x, hx, hy⟩, by simpa using hn⟩)
      rw [hnew] at this
      exact List.not_mem_nil this
    · next hnew =>
      have hne : 0 < (firstOcc ((T.flatMap (a.succs v)).filter (· ∉ T))).length :=
        List.length_pos_iff.mpr hnew
      have ih := closure_closed n (T ++ firstOcc ((T.flatMap (a.succs v)).filter (· ∉ T)))
        (List.nodup_append.mpr ⟨hnd, nodup_firstOcc _, fun x hx y hy hxy => by
          subst hxy
          have := (List.mem_filter.mp (mem_firstOcc.mp hy)).2
          simp [hx] at this⟩)
        (fun x hx => by
          rcases List.mem_append.mp hx with hx | hx
          · exact hsub x hx
          · obtain ⟨z, -, hz⟩ :=
              List.mem_flatMap.mp (List.mem_filter.mp (mem_firstOcc.mp hx)).1
            exact succs_sub hz)
        (by simp only [List.length_append]; omega)
      exact ⟨ih.1, fun x hx => ih.2 x (List.mem_append.mpr (.inl hx))⟩

/-- `reachableFrom c` は、ちょうど `c` から支えを1回以上たどって着く主張。 -/
theorem mem_reachableFrom {a : Argument} {v : View} {c y : String} :
    y ∈ a.reachableFrom v c ↔ Relation.TransGen (Edge a v) c y := by
  constructor
  · exact closure_sound _ _ (fun y hy => .single (mem_succs.mp (mem_firstOcc.mp hy))) y
  · intro h
    have hc := closure_closed (a := a) (v := v) ((a.conclusions v).length + 1)
      (firstOcc (a.succs v c)) (nodup_firstOcc _) (fun x hx => succs_sub (mem_firstOcc.mp hx))
      (by omega)
    induction h with
    | single hxy => exact hc.2 _ (mem_firstOcc.mpr (mem_succs.mpr hxy))
    | tail _ hxy ih => exact hc.1 _ ih _ (mem_succs.mpr hxy)

end Argument

theorem mem_circular_iff {a : Argument} {v : View} {c : String} :
    c ∈ circular a v ↔ (c ∈ (a.claimsIn v).map (·.id) ∧ Circular a v c) := by
  simp only [circular, mem_firstOcc, List.mem_filter, decide_eq_true_eq,
    Argument.mem_reachableFrom, Circular]

theorem circular_nodup (a : Argument) (v : View) : (circular a v).Nodup := nodup_firstOcc _

/-! ## 要らない前提と、すべての経路が通る主張 -/

theorem mem_idsWithRole {a : Argument} {v : View} {r : Role} {c : String} :
    c ∈ a.idsWithRole v r ↔ a.HasRole v r c := by
  simp only [Argument.idsWithRole, mem_firstOcc, List.mem_map, List.mem_filter, decide_eq_true_eq,
    Argument.HasRole]
  constructor
  · rintro ⟨cl, ⟨hcl, hr⟩, rfl⟩; exact ⟨cl, hcl, rfl, hr⟩
  · rintro ⟨cl, hcl, rfl, hr⟩; exact ⟨cl, ⟨hcl, hr⟩, rfl⟩

theorem mem_pairsByDrop {a : Argument} {xs : List String} {keep : Bool → Bool} {c x : String} :
    (c, x) ∈ a.pairsByDrop (a.dropReach xs) keep ↔
      a.HasRole .document .conclusion c ∧ Reached a .document c ∧ x ∈ xs ∧
        keep (reached (a.dropClaim x) .document c) = true := by
  simp only [Argument.pairsByDrop, Argument.dropReach, List.mem_flatMap, mem_idsWithRole]
  constructor
  · rintro ⟨c', hc', hm⟩
    split at hm
    · next hr =>
      obtain ⟨d, hd, he⟩ := List.mem_map.mp hm
      obtain ⟨hd, hk⟩ := List.mem_filter.mp hd
      obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hd
      cases he
      exact ⟨hc', (reached_iff _ _ _).mp hr, hx', hk⟩
    · simp at hm
  · rintro ⟨hc, hr, hx, hk⟩
    refine ⟨c, hc, ?_⟩
    simp only [(reached_iff _ _ _).mpr hr, ↓reduceIte]
    exact List.mem_map.mpr ⟨(x, reachSet (a.dropClaim x) .document),
      List.mem_filter.mpr ⟨List.mem_map.mpr ⟨x, hx, rfl⟩, hk⟩, rfl⟩

/-! ## 関わる -/

theorem reflTransGen_iff {r : String → String → Prop} {x c : String} :
    Relation.ReflTransGen r x c ↔ x = c ∨ Relation.TransGen r x c := by
  constructor
  · intro h
    induction h with
    | refl => exact .inl rfl
    | tail _ e ih =>
      rcases ih with rfl | ih
      · exact .inr (.single e)
      · exact .inr (.tail ih e)
  · rintro (rfl | h)
    · exact .refl
    · induction h with
      | single e => exact .tail .refl e
      | tail _ e ih => exact .tail ih e

theorem relevant_iff {a : Argument} {x c : String} : relevant a x c = true ↔ Relevant a x c := by
  simp only [relevant, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Argument.mem_reachableFrom,
    Relevant, reflTransGen_iff]

theorem mem_unnecessaryPremises_iff {a : Argument} {c p : String} :
    (c, p) ∈ unnecessaryPremises a ↔ Unnecessary a c p := by
  simp only [unnecessaryPremises, List.mem_filter, mem_pairsByDrop, mem_idsWithRole, id, reached_iff,
    relevant_iff, Unnecessary, and_assoc]

/-! ## どこにも使われない主張 -/

theorem mem_unusedClaims_iff {a : Argument} {x : String} : x ∈ unusedClaims a ↔ Unused a x := by
  simp only [unusedClaims, mem_firstOcc, List.mem_map, List.mem_filter, decide_eq_true_eq, Unused]
  constructor
  · rintro ⟨cl, ⟨hcl, hs, hr, hc, ho, hrep⟩, rfl⟩
    refine ⟨⟨cl, hcl, rfl, hs, hr⟩, fun c hc' hrel => ?_, ho, hrep⟩
    have := hc c (mem_idsWithRole.mpr hc')
    rw [relevant_iff.mpr hrel] at this
    cases this
  · rintro ⟨⟨cl, hcl, rfl, hs, hr⟩, hc, ho, hrep⟩
    refine ⟨cl, ⟨hcl, hs, hr, fun c hc' => ?_, ho, hrep⟩, rfl⟩
    cases h : relevant a cl.id c
    · rfl
    · exact absurd (relevant_iff.mp h) (hc c (mem_idsWithRole.mp hc'))

theorem unusedClaims_nodup (a : Argument) : (unusedClaims a).Nodup := nodup_firstOcc _

theorem mem_chokepoints_iff {a : Argument} {c x : String} :
    (c, x) ∈ chokepoints a ↔ Chokepoint a c x := by
  simp only [chokepoints, mem_pairsByDrop, mem_idsWithRole, Bool.not_eq_true', Chokepoint]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, fun h => by rw [(reached_iff _ _ _).mpr h] at h4; cases h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, ?_⟩
    cases h : reached (a.dropClaim x) .document c
    · rfl
    · exact absurd ((reached_iff _ _ _).mp h) h4

end CatdocArgue
