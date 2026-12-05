import CatdocArgue.Verify.Tree
import CatdocArgue.Proofs.Findings

/-! # 別の経路の列挙が定義どおりであることの証明

- 遅延リストの操作は、`toList` で見れば、リストの同じ名前の操作と同じ。
- `enum a n path c` の要素は、ちょうど高さ `n` 以下の木(`mem_enum`)。
- 定義を満たす木は、高さ `(支えの数) + 1` 以下にできる(`treeAt_bound`)。道の上の主張は重複せず、
  葉を除けばどれも支えの結論だからである。
- `takeDistinct` は、重複なしに先頭から取り、`limit` に届かなければすべて取る。 -/

namespace CatdocArgue

namespace LList

variable {α β : Type}

@[simp] theorem toList_nil : (nil : LList α).toList = [] := rfl
@[simp] theorem toList_cons {x : α} {r : Unit → LList α} : (cons x r).toList = x :: (r ()).toList := rfl

@[simp] theorem toList_ofList : ∀ l : List α, (ofList l).toList = l
  | [] => rfl
  | x :: xs => by simp [ofList, toList_ofList xs]

@[simp] theorem toList_append (m : Unit → LList α) : ∀ s : LList α, (s.append m).toList = s.toList ++ (m ()).toList
  | nil => by simp [append]
  | cons x r => by simp [append, toList_append m (r ())]

@[simp] theorem toList_bind (f : α → LList β) : ∀ s : LList α, (s.bind f).toList = s.toList.flatMap fun x => (f x).toList
  | nil => by simp [bind]
  | cons x r => by simp [bind, toList_bind f (r ())]

@[simp] theorem toList_flatMapList (f : α → LList β) :
    ∀ l : List α, (flatMapList f l).toList = l.flatMap fun x => (f x).toList
  | [] => by simp [flatMapList]
  | x :: xs => by simp [flatMapList, toList_flatMapList f xs]

@[simp] theorem toList_map (f : α → β) : ∀ s : LList α, (s.map f).toList = s.toList.map f
  | nil => by simp [map]
  | cons x r => by simp [map, toList_map f (r ())]

@[simp] theorem toList_filter (p : α → Bool) : ∀ s : LList α, (s.filter p).toList = s.toList.filter p
  | nil => by simp [filter]
  | cons x r => by
    by_cases h : p x = true
    · simp [filter, h, toList_filter p (r ())]
    · simp [filter, h, toList_filter p (r ())]

variable [DecidableEq α]

theorem mem_takeDistinct {n : Nat} {x : α} :
    ∀ (s : LList α) (acc : List α), x ∈ takeDistinct n acc s → x ∈ acc ∨ x ∈ s.toList
  | nil, acc, h => .inl h
  | cons y r, acc, h => by
    simp only [takeDistinct] at h
    split at h
    · exact .inl h
    · split at h
      · rcases mem_takeDistinct (r ()) acc h with h | h
        · exact .inl h
        · exact .inr (by simp [h])
      · split at h
        · rcases List.mem_append.mp h with h | h
          · exact .inl h
          · exact .inr (by simp_all)
        · rcases mem_takeDistinct (r ()) _ h with h | h
          · rcases List.mem_append.mp h with h | h
            · exact .inl h
            · exact .inr (by simp_all)
          · exact .inr (by simp [h])

theorem nodup_takeDistinct {n : Nat} :
    ∀ (s : LList α) (acc : List α), acc.Nodup → (takeDistinct n acc s).Nodup
  | nil, _, h => h
  | cons y r, acc, h => by
    simp only [takeDistinct]
    have h' : (acc ++ [y]).Nodup ∨ y ∈ acc := by
      by_cases hy : y ∈ acc
      · exact .inr hy
      · refine .inl (List.nodup_append.mpr ⟨h, by simp, ?_⟩)
        intro a ha b hb hab
        rw [List.mem_singleton] at hb
        subst hb; subst hab; exact hy ha
    split
    · exact h
    · split
      · exact nodup_takeDistinct (r ()) acc h
      · next hy =>
        have h2 : (acc ++ [y]).Nodup := h'.resolve_right hy
        split
        · exact h2
        · exact nodup_takeDistinct (r ()) _ h2

theorem length_takeDistinct {n : Nat} :
    ∀ (s : LList α) (acc : List α), acc.length ≤ n → (takeDistinct n acc s).length ≤ n
  | nil, _, h => h
  | cons y r, acc, h => by
    simp only [takeDistinct]
    split
    · exact h
    · split
      · exact length_takeDistinct (r ()) acc h
      · split
        · simp; omega
        · exact length_takeDistinct (r ()) _ (by simp; omega)

theorem acc_sub_takeDistinct {n : Nat} {x : α} :
    ∀ (s : LList α) (acc : List α), x ∈ acc → x ∈ takeDistinct n acc s
  | nil, _, h => h
  | cons y r, acc, h => by
    simp only [takeDistinct]
    split
    · exact h
    · split
      · exact acc_sub_takeDistinct (r ()) acc h
      · split
        · exact List.mem_append.mpr (.inl h)
        · exact acc_sub_takeDistinct (r ()) _ (List.mem_append.mpr (.inl h))

/-- 取ったものが `n` 個に届かなければ、すべて取っている。 -/
theorem takeDistinct_complete {n : Nat} {x : α} :
    ∀ (s : LList α) (acc : List α), (takeDistinct n acc s).length < n → x ∈ s.toList →
      x ∈ takeDistinct n acc s
  | nil, _, _, h => by simp at h
  | cons y r, acc, hl, h => by
    simp only [takeDistinct] at hl ⊢
    split
    · next hn => simp only [hn, ↓reduceIte] at hl; omega
    · next hn =>
      simp only [hn, ↓reduceIte] at hl
      split
      · next hy =>
        simp only [hy, ↓reduceIte] at hl
        rcases List.mem_cons.mp h with rfl | h
        · exact acc_sub_takeDistinct (r ()) acc hy
        · exact takeDistinct_complete (r ()) acc hl h
      · next hy =>
        simp only [hy, ↓reduceIte] at hl
        split
        · next hn1 => simp only [hn1, ↓reduceIte] at hl; simp at hl; omega
        · next hn1 =>
          simp only [hn1, ↓reduceIte] at hl
          rcases List.mem_cons.mp h with rfl | h
          · exact acc_sub_takeDistinct (r ()) _ (by simp)
          · exact takeDistinct_complete (r ()) _ hl h

end LList

theorem Pointwise3.mono {β γ : Type} {R R' : String → β → γ → Prop}
    (h : ∀ p k g, R p k g → R' p k g) :
    ∀ {ps ks gs}, Pointwise3 R ps ks gs → Pointwise3 R' ps ks gs
  | [], [], [], _ => trivial
  | _ :: _, _ :: _, _ :: _, ⟨h1, h2⟩ => ⟨h _ _ _ h1, Pointwise3.mono h h2⟩
  | [], [], _ :: _, hp => hp.elim
  | [], _ :: _, _, hp => hp.elim
  | _ :: _, [], _, hp => hp.elim
  | _ :: _, _ :: _, [], hp => hp.elim

namespace Argument

theorem mem_kidsOf {e : String → LList (Tree × List String)} :
    ∀ {ps : List String} {ks : List Tree} {Γs : List (List String)},
      (ks, Γs) ∈ (kidsOf e ps).toList ↔ Pointwise3 (fun p k Γ => (k, Γ) ∈ (e p).toList) ps ks Γs
  | [], ks, Γs => by
    cases ks <;> cases Γs <;> simp [kidsOf, Pointwise3]
  | p :: ps, ks, Γs => by
    simp only [kidsOf, LList.toList_bind, LList.toList_map, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨⟨k, Γ⟩, hk, ⟨ks', Γs'⟩, hks, he⟩
      cases he
      exact ⟨hk, mem_kidsOf.mp hks⟩
    · intro h
      cases ks with
      | nil => cases Γs <;> exact h.elim
      | cons k ks =>
        cases Γs with
        | nil => exact h.elim
        | cons Γ Γs => exact ⟨(k, Γ), h.1, (ks, Γs), mem_kidsOf.mpr h.2, rfl⟩

theorem mem_leaves {a : Argument} {c : String} {t : Tree} {Γ : List String} :
    (t, Γ) ∈ a.leaves c ↔ t = .leaf c ∧ a.IsLeaf c Γ := by
  simp only [leaves, List.mem_flatMap, List.mem_filter, List.mem_append, IsLeaf, decide_eq_true_eq]
  constructor
  · rintro ⟨cl, ⟨hcl, rfl⟩, h⟩
    by_cases hp : cl.role = .premise
    · simp only [hp, ite_true, List.mem_singleton, Prod.mk.injEq, reduceCtorEq, ite_false,
        List.not_mem_nil, or_false] at h
      exact ⟨h.1, cl, hcl, rfl, .inl ⟨hp, h.2⟩⟩
    · by_cases hs : cl.role = .supposition
      · simp only [hs, reduceCtorEq, ite_false, List.not_mem_nil, ite_true, List.mem_singleton,
          Prod.mk.injEq, false_or] at h
        exact ⟨h.1, cl, hcl, rfl, .inr ⟨hs, h.2⟩⟩
      · simp [hp, hs] at h
  · rintro ⟨rfl, cl, hcl, rfl, ⟨hp, rfl⟩ | ⟨hs, rfl⟩⟩
    · exact ⟨cl, ⟨hcl, rfl⟩, by simp [hp]⟩
    · exact ⟨cl, ⟨hcl, rfl⟩, by simp [hs]⟩

/-- `enum a n path c` の要素は、ちょうど高さ `n` 以下で道 `path` の下で `c` に至る木。 -/
theorem mem_enum {a : Argument} :
    ∀ {n : Nat} {path : List String} {c : String} {t : Tree} {Γ : List String},
      (t, Γ) ∈ (a.enum n path c).toList ↔ TreeAt a n path c t Γ
  | 0, _, _, _, _ => by simp [enum, TreeAt]
  | n + 1, path, c, t, Γ => by
    simp only [enum]
    by_cases hc : c ∈ path
    · simp only [hc, ite_true, LList.toList_nil, List.not_mem_nil, false_iff]
      cases t <;> simp [TreeAt, hc]
    · simp only [hc, ite_false, LList.toList_append, LList.toList_ofList, LList.toList_flatMapList,
        LList.toList_map, List.mem_append, mem_leaves, List.mem_flatMap, List.mem_filter,
        List.mem_map, decide_eq_true_eq]
      cases t with
      | leaf x =>
        simp only [Tree.leaf.injEq, TreeAt, hc, not_false_eq_true, true_and]
        constructor
        · rintro (⟨rfl, h⟩ | h)
          · exact ⟨rfl, h⟩
          · simp at h
        · rintro ⟨rfl, h⟩; exact .inl ⟨rfl, h⟩
      | node sid kids =>
        simp only [reduceCtorEq, false_and, false_or, TreeAt, hc, not_false_eq_true, true_and]
        constructor
        · rintro ⟨s, ⟨hs, rfl⟩, ⟨ks, Γs⟩, hks, he⟩
          simp only [Prod.mk.injEq, Tree.node.injEq] at he
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
          exact ⟨s, hs, rfl, rfl, Γs,
            (mem_kidsOf.mp hks).mono fun p k g h => mem_enum.mp h, rfl⟩
        · rintro ⟨s, hs, rfl, rfl, Γs, hp, rfl⟩
          exact ⟨s, ⟨hs, rfl⟩, ⟨kids, Γs⟩,
            mem_kidsOf.mpr (hp.mono fun p k g h => mem_enum.mpr h), rfl⟩

/-- 定義を満たす木は、高さ `(支えの数) + 1 - (道の長さ)` 以下にできる。 -/
theorem treeAt_bound {a : Argument} :
    ∀ {n : Nat} {path : List String} {c : String} {t : Tree} {Γ : List String},
      TreeAt a n path c t Γ → path.Nodup →
      (∀ x ∈ path, x ∈ (a.supportsIn .withProposals).map (·.conclusion)) →
      TreeAt a ((a.supportsIn .withProposals).length + 1 - path.length) path c t Γ
  | 0, _, _, _, _, h, _, _ => h.elim
  | n + 1, path, c, t, Γ, h, hnd, hsub => by
    have hlen : path.length ≤ (a.supportsIn .withProposals).length := by
      have := List.Nodup.length_le_of_subset hnd hsub
      simpa using this
    cases t with
    | leaf x =>
      obtain ⟨m, hm⟩ : ∃ m, (a.supportsIn .withProposals).length + 1 - path.length = m + 1 :=
        ⟨(a.supportsIn .withProposals).length - path.length, by omega⟩
      rw [hm]; exact h
    | node sid kids =>
      obtain ⟨hc, s, hs, rfl, rfl, Γs, hp, rfl⟩ := h
      have hnd' : (s.conclusion :: path).Nodup := List.nodup_cons.mpr ⟨hc, hnd⟩
      have hsub' : ∀ x ∈ s.conclusion :: path, x ∈ (a.supportsIn .withProposals).map (·.conclusion) := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_map_of_mem hs
        · exact hsub x hx
      have hlen' : path.length + 1 ≤ (a.supportsIn .withProposals).length := by
        have := List.Nodup.length_le_of_subset hnd' hsub'
        simpa using this
      have hm : (a.supportsIn .withProposals).length + 1 - path.length =
          ((a.supportsIn .withProposals).length + 1 - (s.conclusion :: path).length) + 1 := by
        simp; omega
      rw [hm]
      exact ⟨hc, s, hs, rfl, rfl, Γs, hp.mono fun p k g h => treeAt_bound h hnd' hsub', rfl⟩

theorem mem_alternativeStream {a : Argument} {c : String} {t : Tree} :
    (c, t) ∈ a.alternativeStream.toList ↔
      a.HasRole .withProposals .conclusion c ∧ TreeAt a a.treeFuel [] c t [] ∧ t.UsesProposal a := by
  simp only [alternativeStream, LList.toList_flatMapList, LList.toList_map, LList.toList_filter,
    List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, List.isEmpty_iff,
    mem_idsWithRole, Tree.UsesProposal]
  constructor
  · rintro ⟨c', hc, ⟨t', Γ⟩, ⟨ht, rfl, hu⟩, he⟩
    cases he
    exact ⟨hc, mem_enum.mp ht, hu⟩
  · rintro ⟨hc, ht, hu⟩
    exact ⟨c, hc, ⟨t, []⟩, ⟨mem_enum.mpr ht, rfl, hu⟩, rfl⟩

end Argument

/-- 返す別の経路は、どれも定義を満たす。 -/
theorem alternatives_sound {a : Argument} {c : String} {t : Tree} :
    (c, t) ∈ alternatives a → Alternative a c t := by
  intro h
  rcases LList.mem_takeDistinct _ _ h with h | h
  · simp at h
  · obtain ⟨hc, ht, hu⟩ := Argument.mem_alternativeStream.mp h
    exact ⟨hc, ⟨_, ht⟩, hu⟩

/-- 返した数が上限より少なければ、定義を満たす別の経路をすべて返している。 -/
theorem alternatives_complete {a : Argument} {c : String} {t : Tree} :
    (alternatives a).length < a.limit → Alternative a c t → (c, t) ∈ alternatives a := by
  rintro hl ⟨hc, ⟨n, ht⟩, hu⟩
  apply LList.takeDistinct_complete _ _ hl
  refine Argument.mem_alternativeStream.mpr ⟨hc, ?_, hu⟩
  have := Argument.treeAt_bound ht List.nodup_nil (by simp)
  simpa [Argument.treeFuel] using this

/-- 返す別の経路に重複はない。 -/
theorem alternatives_nodup (a : Argument) : (alternatives a).Nodup :=
  LList.nodup_takeDistinct _ _ List.nodup_nil

/-- 返す別の経路は、上限の数以下。 -/
theorem alternatives_length_le (a : Argument) : (alternatives a).length ≤ a.limit :=
  LList.length_takeDistinct _ _ (Nat.zero_le _)

end CatdocArgue
