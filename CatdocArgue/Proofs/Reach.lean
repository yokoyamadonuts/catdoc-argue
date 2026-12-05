import CatdocArgue.Verify.Reach

/-! # 「届く」の計算が定義どおりであることの証明

- `→`:飽和の途中のどの組も `Reach` を満たす(`Reach` が3つの規則で閉じていることから)。
- `←`:飽和の結果は3つの規則で閉じている。組はすべて「主張の ID か支えの結論」と「仮定の列の部分列」の組
  (`pairSpace`)に入り、重複がないので、数は `pairSpace` の長さを超えない。新しい組を足すたびに1つ以上増えるので、
  上限 `reachFuel` までに新しい組が出なくなり、そこで閉じている。 -/

namespace CatdocArgue

/-! ## `dedup` -/

theorem mem_dedup {x : String × List String} : ∀ {l}, x ∈ dedup l ↔ x ∈ l
  | [] => by simp [dedup]
  | y :: ys => by
    unfold dedup
    by_cases h : y ∈ dedup ys
    · simp only [h, ite_true, List.mem_cons, mem_dedup]
      constructor
      · exact Or.inr
      · rintro (rfl | hx)
        · exact mem_dedup.mp h
        · exact hx
    · simp [h, mem_dedup]

theorem nodup_dedup : ∀ l, (dedup l).Nodup
  | [] => by simp [dedup]
  | y :: ys => by
    unfold dedup
    by_cases h : y ∈ dedup ys
    · simp only [h, ite_true]; exact nodup_dedup ys
    · simp only [h, ite_false]; exact List.nodup_cons.mpr ⟨h, nodup_dedup ys⟩

/-! ## `norm` -/

namespace Argument

theorem mem_norm {a : Argument} {v : View} {xs : List String} {z : String} :
    z ∈ a.norm v xs ↔ z ∈ a.suppositionIds v ∧ z ∈ xs := by
  simp [norm]

/-- `norm` は、要素の集まりだけで決まる。 -/
theorem norm_congr {a : Argument} {v : View} {xs ys : List String}
    (h : ∀ z ∈ a.suppositionIds v, z ∈ xs ↔ z ∈ ys) : a.norm v xs = a.norm v ys := by
  unfold norm
  apply List.filter_congr
  intro z hz
  simp [h z hz]

theorem norm_append_norm {a : Argument} {v : View} {xs ys : List String} :
    a.norm v (xs ++ a.norm v ys) = a.norm v (xs ++ ys) :=
  norm_congr fun z hz => by simp [mem_norm, hz]

theorem norm_filter_norm {a : Argument} {v : View} {xs : List String} {d : List String} :
    a.norm v ((a.norm v xs).filter (· ∉ d)) = a.norm v (xs.filter (· ∉ d)) :=
  norm_congr fun z hz => by simp [mem_norm, hz]

end Argument

/-! ## `Reach` は閉じている -/

theorem Pointwise.mono {R R' : String → List String → Prop} (h : ∀ p Γ, R p Γ → R' p Γ) :
    ∀ {ps Γs}, Pointwise R ps Γs → Pointwise R' ps Γs
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h1, h2⟩ => ⟨h _ _ h1, Pointwise.mono h h2⟩
  | [], _ :: _, hp => hp.elim
  | _ :: _, [], hp => hp.elim

theorem reach_closed (a : Argument) (v : View) : Closed a v (Reach a v) where
  premise c hc hr _ hR := hR.premise c hc hr
  supposition c hc hr _ hR := hR.supposition c hc hr
  support s hs Γs hp R hR := hR.support s hs Γs (hp.mono fun _ _ h => h R hR)

/-! ## `combos` -/

namespace Argument

/-- `combos` の要素は、前提ごとに `S` の組を選んだときの、開いた仮定の列の和(`norm` した形)。 -/
theorem mem_combos {a : Argument} {v : View} {S : List (String × List String)} {g : List String} :
    ∀ {ps : List String}, g ∈ a.combos v S ps ↔
      ∃ Γs, Pointwise (fun p Γ => (p, Γ) ∈ S) ps Γs ∧ g = a.norm v Γs.flatten
  | [] => by
    simp only [combos, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨[], trivial, by simp [norm]⟩
    · rintro ⟨Γs, hp, rfl⟩
      cases Γs with
      | nil => simp [norm]
      | cons _ _ => exact hp.elim
  | p :: ps => by
    simp only [combos, List.mem_flatMap, List.mem_filter, List.mem_map, mem_combos]
    constructor
    · rintro ⟨pg, ⟨hpg, hp⟩, g', ⟨Γs, hΓs, rfl⟩, rfl⟩
      refine ⟨pg.2 :: Γs, ⟨?_, hΓs⟩, ?_⟩
      · have : pg.1 = p := of_decide_eq_true hp
        rw [← this]; exact hpg
      · simp [norm_append_norm]
    · rintro ⟨Γs, hΓs, rfl⟩
      cases Γs with
      | nil => exact hΓs.elim
      | cons Γ Γs =>
        obtain ⟨h1, h2⟩ := hΓs
        exact ⟨(p, Γ), ⟨h1, by simp⟩, _, ⟨Γs, h2, rfl⟩, by simp [norm_append_norm]⟩

theorem mem_derive {a : Argument} {v : View} {S : List (String × List String)} {x} :
    x ∈ a.derive v S ↔ ∃ s ∈ a.supportsIn v, ∃ Γs, Pointwise (fun p Γ => (p, Γ) ∈ S) s.premises Γs ∧
      x = (s.conclusion, a.norm v (Γs.flatten.filter (· ∉ s.discharges))) := by
  simp only [derive, List.mem_flatMap, List.mem_map, mem_combos]
  constructor
  · rintro ⟨s, hs, g, ⟨Γs, hΓs, rfl⟩, rfl⟩
    exact ⟨s, hs, Γs, hΓs, by rw [norm_filter_norm]⟩
  · rintro ⟨s, hs, Γs, hΓs, rfl⟩
    exact ⟨s, hs, _, ⟨Γs, hΓs, rfl⟩, by rw [norm_filter_norm]⟩

/-! ## 飽和の健全性 -/

theorem baseSet_reach {a : Argument} {v : View} {x} (h : x ∈ a.baseSet v) : Reach a v x.1 x.2 := by
  simp only [baseSet, List.mem_append, List.mem_map, List.mem_filter] at h
  rcases h with ⟨c, ⟨hc, hr⟩, rfl⟩ | ⟨c, ⟨hc, hr⟩, rfl⟩
  · exact fun R hR => hR.premise c hc (of_decide_eq_true hr)
  · exact fun R hR => hR.supposition c hc (of_decide_eq_true hr)

theorem derive_reach {a : Argument} {v : View} {S : List (String × List String)}
    (hS : ∀ x ∈ S, Reach a v x.1 x.2) {x} (h : x ∈ a.derive v S) : Reach a v x.1 x.2 := by
  obtain ⟨s, hs, Γs, hΓs, rfl⟩ := mem_derive.mp h
  exact (reach_closed a v).support s hs Γs (hΓs.mono fun p Γ h => hS (p, Γ) h)

theorem saturate_reach {a : Argument} {v : View} :
    ∀ (n : Nat) (S : List (String × List String)), (∀ x ∈ S, Reach a v x.1 x.2) →
      ∀ x ∈ a.saturate v n S, Reach a v x.1 x.2
  | 0, S, hS => by simpa [saturate] using hS
  | n + 1, S, hS => by
    simp only [saturate]
    split
    · exact hS
    · apply saturate_reach n
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hS x hx
      · exact derive_reach hS (List.mem_filter.mp (mem_dedup.mp hx)).1

/-! ## 飽和の完全性 -/

/-- 部分列の一覧。 -/
def subs : List String → List (List String)
  | [] => [[]]
  | x :: xs => subs xs ++ (subs xs).map (x :: ·)

theorem length_subs : ∀ l, (subs l).length = 2 ^ l.length
  | [] => rfl
  | x :: xs => by simp [subs, length_subs xs, Nat.pow_succ]; omega

theorem filter_mem_subs (p : String → Bool) : ∀ l, l.filter p ∈ subs l
  | [] => by simp [subs]
  | x :: xs => by
    by_cases h : p x = true
    · simp only [List.filter_cons, h, ite_true, subs, List.mem_append, List.mem_map]
      exact .inr ⟨_, filter_mem_subs p xs, rfl⟩
    · simp only [List.filter_cons, h, subs, List.mem_append]
      exact .inl (filter_mem_subs p xs)

theorem nil_mem_subs : ∀ l, [] ∈ subs l
  | [] => by simp [subs]
  | _ :: xs => List.mem_append.mpr (.inl (nil_mem_subs xs))

theorem singleton_mem_subs {x : String} : ∀ {l}, x ∈ l → [x] ∈ subs l
  | [], h => by simp at h
  | y :: ys, h => by
    simp only [subs, List.mem_append, List.mem_map]
    rcases List.mem_cons.mp h with rfl | h
    · exact .inr ⟨[], nil_mem_subs ys, rfl⟩
    · exact .inl (singleton_mem_subs h)

/-- 組の入りうる範囲:主張の ID か支えの結論と、仮定の列の部分列の組。 -/
def pairSpace (a : Argument) (v : View) : List (String × List String) :=
  ((a.claimsIn v).map (·.id) ++ (a.supportsIn v).map (·.conclusion)).flatMap fun c =>
    (subs (a.suppositionIds v)).map (c, ·)

theorem length_flatMap_pairs (L : List (List String)) :
    ∀ ids : List String, (ids.flatMap fun c => L.map (c, ·)).length = ids.length * L.length
  | [] => by simp
  | c :: cs => by
    simp only [List.flatMap_cons, List.length_append, List.length_map, length_flatMap_pairs L cs,
      List.length_cons, Nat.succ_mul]
    omega

theorem length_pairSpace (a : Argument) (v : View) :
    (a.pairSpace v).length + 1 = a.reachFuel v := by
  unfold pairSpace reachFuel
  rw [length_flatMap_pairs, length_subs]
  simp

theorem mem_pairSpace {a : Argument} {v : View} {c : String} {t : List String}
    (hc : c ∈ (a.claimsIn v).map (·.id) ++ (a.supportsIn v).map (·.conclusion))
    (ht : t ∈ subs (a.suppositionIds v)) : (c, t) ∈ a.pairSpace v :=
  List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨t, ht, rfl⟩⟩

theorem baseSet_sub_pairSpace {a : Argument} {v : View} {x} (h : x ∈ a.baseSet v) :
    x ∈ a.pairSpace v := by
  simp only [baseSet, List.mem_append, List.mem_map, List.mem_filter] at h
  rcases h with ⟨c, ⟨hc, -⟩, rfl⟩ | ⟨c, ⟨hc, hr⟩, rfl⟩
  · exact mem_pairSpace (List.mem_append.mpr (.inl (List.mem_map_of_mem hc))) (nil_mem_subs _)
  · refine mem_pairSpace (List.mem_append.mpr (.inl (List.mem_map_of_mem hc)))
      (singleton_mem_subs ?_)
    simp only [suppositionIds, List.mem_eraseDups, List.mem_map, List.mem_filter]
    exact ⟨c, ⟨hc, hr⟩, rfl⟩

theorem derive_sub_pairSpace {a : Argument} {v : View} {S : List (String × List String)} {x}
    (h : x ∈ a.derive v S) : x ∈ a.pairSpace v := by
  obtain ⟨s, hs, Γs, -, rfl⟩ := mem_derive.mp h
  exact mem_pairSpace (List.mem_append.mpr (.inr (List.mem_map_of_mem hs))) (filter_mem_subs _ _)

/-- 上限が足りていれば、飽和の結果は規則3で閉じていて、始めの組をすべて含む。 -/
theorem saturate_closed {a : Argument} {v : View} :
    ∀ (n : Nat) (S : List (String × List String)), S.Nodup → (∀ x ∈ S, x ∈ a.pairSpace v) →
      (a.pairSpace v).length < S.length + n →
      (∀ x ∈ a.derive v (a.saturate v n S), x ∈ a.saturate v n S) ∧ (∀ x ∈ S, x ∈ a.saturate v n S)
  | 0, S, hnd, hsub, hlen => by
    have := List.Nodup.length_le_of_subset hnd hsub
    omega
  | n + 1, S, hnd, hsub, hlen => by
    simp only [saturate]
    split
    · next hnew =>
      refine ⟨fun x hx => Classical.byContradiction fun hn => ?_, fun _ h => h⟩
      have : x ∈ dedup ((a.derive v S).filter (· ∉ S)) :=
        mem_dedup.mpr (List.mem_filter.mpr ⟨hx, by simpa using hn⟩)
      rw [hnew] at this
      exact List.not_mem_nil this
    · next hnew =>
      have hne : 0 < (dedup ((a.derive v S).filter (· ∉ S))).length :=
        List.length_pos_iff.mpr hnew
      have ih := saturate_closed n (S ++ dedup ((a.derive v S).filter (· ∉ S)))
        (List.nodup_append.mpr ⟨hnd, nodup_dedup _, fun x hx y hy hxy => by
          subst hxy
          have := (List.mem_filter.mp (mem_dedup.mp hy)).2
          simp [hx] at this⟩)
        (fun x hx => by
          rcases List.mem_append.mp hx with hx | hx
          · exact hsub x hx
          · exact derive_sub_pairSpace (List.mem_filter.mp (mem_dedup.mp hx)).1)
        (by simp only [List.length_append]; omega)
      exact ⟨ih.1, fun x hx => ih.2 x (List.mem_append.mpr (.inl hx))⟩

end Argument

open Argument in
theorem reachSet_closed (a : Argument) (v : View) :
    Closed a v (fun c Γ => (c, Γ) ∈ reachSet a v) := by
  have h := saturate_closed (a := a) (v := v) (a.reachFuel v) (dedup (a.baseSet v))
    (nodup_dedup _) (fun x hx => baseSet_sub_pairSpace (mem_dedup.mp hx))
    (by have := length_pairSpace a v; omega)
  have hbase : ∀ x ∈ a.baseSet v, x ∈ reachSet a v := fun x hx => h.2 x (mem_dedup.mpr hx)
  refine ⟨fun c hc hr => hbase _ ?_, fun c hc hr => hbase _ ?_, fun s hs Γs hp => h.1 _ ?_⟩
  · simp only [baseSet, List.mem_append, List.mem_map, List.mem_filter]
    exact .inl ⟨c, ⟨hc, by simp [hr]⟩, rfl⟩
  · simp only [baseSet, List.mem_append, List.mem_map, List.mem_filter]
    exact .inr ⟨c, ⟨hc, by simp [hr]⟩, rfl⟩
  · exact mem_derive.mpr ⟨s, hs, Γs, hp, rfl⟩

/-- 計算した組は、ちょうど `Reach` を満たす組。 -/
theorem mem_reachSet_iff (a : Argument) (v : View) (c : String) (Γ : List String) :
    (c, Γ) ∈ reachSet a v ↔ Reach a v c Γ := by
  constructor
  · intro h
    exact Argument.saturate_reach _ _ (fun x hx => Argument.baseSet_reach (mem_dedup.mp hx)) _ h
  · intro h
    exact h _ (reachSet_closed a v)

/-- `reached` は、ちょうど `Reached`。 -/
theorem reached_iff (a : Argument) (v : View) (c : String) : reached a v c = true ↔ Reached a v c := by
  simp [reached, Reached, mem_reachSet_iff]

end CatdocArgue
