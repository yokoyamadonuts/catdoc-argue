import CatdocArgue.Verify.Image

/-! # 像の木の検査が定義どおりであることと、像の接ぎ合わせ

- `imageErrors_eq_nil_iff`:誤りがないのは、木が射の像であるとき、そのときに限る。
- `image_graft`:射 `f`(出力の像 `x`)の像 `t₁` を、射 `g` の像 `t₂` の葉 `x` に接ぐと、合成した射
  (`g` の入力 `x` を `f` の入力で置き換えたもの)の像になる。つまり、対応は射の合成を保つ。 -/

namespace CatdocArgue

/-- 木についての帰納法:節では、子のすべてについて成り立つと仮定してよい。 -/
theorem Tree.induction {P : Tree → Prop} (hl : ∀ x, P (.leaf x))
    (hn : ∀ s kids, (∀ k ∈ kids, P k) → P (.node s kids)) : ∀ t, P t
  | .leaf x => hl x
  | .node s kids => hn s kids fun k _ => Tree.induction hl hn k
termination_by t => sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem ‹k ∈ kids›
  simp_wf; omega

theorem structErrors_eq_nil_iff {a : Argument} {ins : List String} :
    ∀ t, structErrors a ins t = [] ↔ t.WellBuilt a ins := by
  intro t
  induction t using Tree.induction with
  | hl x =>
    constructor
    · intro h
      unfold structErrors at h
      split at h
      · exact .leaf ‹_›
      · simp at h
    · intro h
      cases h with
      | leaf h => simp [structErrors, h]
  | hn sid kids ih =>
    rw [structErrors.eq_2, List.append_eq_nil_iff, List.flatMap_eq_nil_iff]
    constructor
    · rintro ⟨h1, h2⟩
      cases hs : a.supportById sid with
      | none => simp [hs] at h1
      | some s =>
        simp only [hs] at h1
        split at h1
        · exact .node s hs ‹_› fun k hk => (ih k hk).mp (h2 k hk)
        · simp at h1
    · intro h
      cases h with
      | node s hs hr hk => exact ⟨by simp [hs, hr], fun k hk' => (ih k hk').mpr (hk k hk')⟩

/-- 作りが整った木には、根がある。 -/
theorem root_of_wellBuilt {a : Argument} {ins : List String} {t : Tree} (h : t.WellBuilt a ins) :
    ∃ r, t.root a = some r := by
  cases h with
  | leaf => exact ⟨_, rfl⟩
  | node s hs =>
    refine ⟨s.conclusion, ?_⟩
    simp only [Argument.supportById] at hs
    simp [Tree.root, hs]

/-- 誤りがないのは、木が射の像であるとき、そのときに限る。 -/
theorem imageErrors_eq_nil_iff {a : Argument} {ins : List String} {c : String} {t : Tree} :
    imageErrors a ins c t = [] ↔ ImageOK a ins c t := by
  unfold imageErrors
  rw [List.eq_nil_iff_forall_not_mem]
  simp only [List.mem_eraseDups]
  rw [← List.eq_nil_iff_forall_not_mem]
  cases hst : structErrors a ins t with
  | cons e es =>
    simp only [reduceCtorEq, false_iff]
    rintro ⟨hw, -⟩
    rw [(structErrors_eq_nil_iff t).mpr hw] at hst
    contradiction
  | nil =>
    have hw := (structErrors_eq_nil_iff t).mp hst
    obtain ⟨r, hr⟩ := root_of_wellBuilt hw
    simp only [shapeErrors, hr, ImageOK, hw, true_and, List.append_eq_nil_iff, List.map_eq_nil_iff,
      List.filter_eq_nil_iff, decide_eq_true_eq, Decidable.not_not, Option.some.injEq]
    by_cases hrc : r = c <;> simp [hrc]

/-! ## 接ぎ合わせ -/

theorem root_graft {a : Argument} {x : String} {u : Tree} (hu : u.root a = some x) :
    ∀ t : Tree, (t.graft x u).root a = t.root a
  | .leaf y => by
    unfold Tree.graft
    split
    · subst_vars; exact hu
    · rfl
  | .node _ _ => by simp [Tree.graft, Tree.root]

theorem wellBuilt_mono {a : Argument} {ins ins' : List String} (hsub : ∀ y ∈ ins, y ∈ ins')
    {t : Tree} (h : t.WellBuilt a ins) : t.WellBuilt a ins' := by
  induction h with
  | leaf h => exact .leaf (h.imp (hsub _) id)
  | node s hs hr _ ih => exact .node s hs hr ih

theorem wellBuilt_graft {a : Argument} {ins₂ ins' : List String} {x : String} {u : Tree}
    (hu : u.WellBuilt a ins') (hur : u.root a = some x) (hsub : ∀ y ∈ ins₂, y ≠ x → y ∈ ins')
    {t : Tree} (h : t.WellBuilt a ins₂) : (t.graft x u).WellBuilt a ins' := by
  induction h with
  | @leaf y h =>
    unfold Tree.graft
    split
    · exact hu
    · exact .leaf (h.imp (fun hy => hsub _ hy ‹_›) id)
  | node s hs hr _ ih =>
    rw [Tree.graft]
    refine .node s hs ?_ ?_
    · rw [List.map_map, ← hr]
      exact List.map_congr_left fun k _ => root_graft hur k
    · intro k hk
      obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hk
      exact ih k' hk'

/-- 入力を増やすと、開いた仮定は減る(増えない)。 -/
theorem opens_anti {a : Argument} {ins ins' : List String} (hsub : ∀ y ∈ ins, y ∈ ins') :
    ∀ t : Tree, ∀ z ∈ t.opens a ins', z ∈ t.opens a ins := by
  intro t
  induction t using Tree.induction with
  | hl y =>
    intro z hz
    simp only [Tree.opens] at hz ⊢
    split at hz
    · rename_i hc
      rw [List.mem_singleton] at hz
      subst hz
      have hp : z ∉ ins ∧ a.IsSupposition z := ⟨fun hy => hc.1 (hsub _ hy), hc.2⟩
      simp [hp]
    · simp at hz
  | hn s kids ih =>
    intro z hz
    simp only [Tree.opens, List.mem_filter, List.mem_flatMap] at hz ⊢
    obtain ⟨⟨k, hk, hzk⟩, hd⟩ := hz
    exact ⟨⟨k, hk, ih k hk z hzk⟩, hd⟩

theorem opens_graft {a : Argument} {ins₂ ins' : List String} {x : String} {u : Tree}
    (hu0 : u.opens a ins' = []) (hsub : ∀ y ∈ ins₂, y ≠ x → y ∈ ins') :
    ∀ t : Tree, ∀ z ∈ (t.graft x u).opens a ins', z ∈ t.opens a ins₂ := by
  intro t
  induction t using Tree.induction with
  | hl y =>
    intro z hz
    by_cases hy : y = x
    · simp only [Tree.graft, hy, ↓reduceIte, hu0] at hz
      simp at hz
    · simp only [Tree.graft, hy, ↓reduceIte, Tree.opens] at hz ⊢
      split at hz
      · rename_i hc
        rw [List.mem_singleton] at hz
        subst hz
        have hp : z ∉ ins₂ ∧ a.IsSupposition z := ⟨fun hy₂ => hc.1 (hsub _ hy₂ hy), hc.2⟩
        simp [hp]
      · simp at hz
  | hn s kids ih =>
    intro z hz
    simp only [Tree.graft, Tree.opens, List.mem_filter, List.mem_flatMap, List.mem_map] at hz ⊢
    obtain ⟨⟨_, ⟨k, hk, rfl⟩, hzk⟩, hd⟩ := hz
    exact ⟨⟨k, hk, ih k hk z hzk⟩, hd⟩

theorem leaves_graft_of_ne {x : String} {u : Tree} {y : String} (hne : y ≠ x) :
    ∀ t : Tree, y ∈ t.leaves → y ∈ (t.graft x u).leaves := by
  intro t
  induction t using Tree.induction with
  | hl z =>
    intro hy
    simp only [Tree.leaves, List.mem_singleton] at hy
    subst hy
    simp [Tree.graft, hne, Tree.leaves]
  | hn s kids ih =>
    intro hy
    simp only [Tree.graft, Tree.leaves, List.mem_flatMap, List.mem_map] at hy ⊢
    obtain ⟨k, hk, hyk⟩ := hy
    exact ⟨_, ⟨k, hk, rfl⟩, ih k hk hyk⟩

theorem leaves_graft_sub {x : String} {u : Tree} {y : String} (hy : y ∈ u.leaves) :
    ∀ t : Tree, x ∈ t.leaves → y ∈ (t.graft x u).leaves := by
  intro t
  induction t using Tree.induction with
  | hl z =>
    intro hx
    simp only [Tree.leaves, List.mem_singleton] at hx
    subst hx
    simp [Tree.graft, hy]
  | hn s kids ih =>
    intro hx
    simp only [Tree.graft, Tree.leaves, List.mem_flatMap, List.mem_map] at hx ⊢
    obtain ⟨k, hk, hxk⟩ := hx
    exact ⟨_, ⟨k, hk, rfl⟩, ih k hk hxk⟩

/-- 像の接ぎ合わせ:型の射 `f`(入力の像 `ins₁`、出力の像 `x`)の像 `t₁` と、射 `g`(入力の像 `ins₂`、
出力の像 `c`)の像 `t₂` について、`x` が `g` の入力の像なら、`t₂` の葉 `x` を `t₁` に置き換えた木は、
合成した射(入力の像 `ins₂.erase x ++ ins₁`、出力の像 `c`)の像である。対応が射の合成を保つことをいう。

計画の主張に、仮定 `hxu`(`x` は `g` の入力の像に1回だけ現れる)を足した。`g` の2つの入力が同じ主張 `x` に
対応していると、`t₂` の葉 `x` はすべて `t₁` に置き換わるので、`ins₂.erase x` に残る `x` が葉に現れなくなる
ことがあるため。 -/
theorem image_graft {a : Argument} {ins₁ ins₂ : List String} {x c : String} {t₁ t₂ : Tree}
    (h₁ : ImageOK a ins₁ x t₁) (h₂ : ImageOK a ins₂ c t₂) (hx : x ∈ ins₂) (hxu : x ∉ ins₂.erase x) :
    ImageOK a (ins₂.erase x ++ ins₁) c (t₂.graft x t₁) := by
  obtain ⟨w₁, r₁, o₁, l₁⟩ := h₁
  obtain ⟨w₂, r₂, o₂, l₂⟩ := h₂
  have hsub₁ : ∀ y ∈ ins₁, y ∈ ins₂.erase x ++ ins₁ := fun y hy => List.mem_append_right _ hy
  have hsub₂ : ∀ y ∈ ins₂, y ≠ x → y ∈ ins₂.erase x ++ ins₁ := fun y hy hne =>
    List.mem_append_left _ ((List.mem_erase_of_ne hne).mpr hy)
  have hu0 : t₁.opens a (ins₂.erase x ++ ins₁) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro z hz
    have := opens_anti hsub₁ t₁ z hz
    rw [o₁] at this
    simp at this
  refine ⟨wellBuilt_graft (wellBuilt_mono hsub₁ w₁) r₁ hsub₂ w₂, ?_, ?_, ?_⟩
  · rw [root_graft r₁, r₂]
  · apply List.eq_nil_iff_forall_not_mem.mpr
    intro z hz
    have := opens_graft hu0 hsub₂ t₂ z hz
    rw [o₂] at this
    simp at this
  · intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · have hne : y ≠ x := fun h => hxu (h ▸ hy)
      exact leaves_graft_of_ne hne t₂ (l₂ y (List.mem_of_mem_erase hy))
    · exact leaves_graft_sub (l₁ y hy) t₂ (l₂ x hx)

end CatdocArgue
