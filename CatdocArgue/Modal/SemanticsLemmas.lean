import CatdocArgue.Modal.Semantics

/-! # 意味論の補題

- `holds_alphaEq`:α同値な式は、同じところで成り立つ。
- `holds_instantiate`:A[n/x] が成り立つのは、x の値を n の値にして A が成り立つとき。
- `holds_update_fresh`:式に現れない名前の解釈を変えても、式が成り立つかは変わらない。 -/

namespace CatdocArgue.Modal

variable {M : Model}

theorem holds_erase (ι : String → M.D) (env : List M.D) (w : M.W) (a : Formula) :
    Holds M ι env w a.erase ↔ Holds M ι env w a := by
  induction a generalizing env w with
  | atom => simp [Formula.erase]
  | bot => simp [Formula.erase]
  | and a b iha ihb => simp [Formula.erase, Holds, iha, ihb]
  | or a b iha ihb => simp [Formula.erase, Holds, iha, ihb]
  | imp a b iha ihb => simp [Formula.erase, Holds, iha, ihb]
  | all h a ih => simp [Formula.erase, Holds, ih]
  | ex h a ih => simp [Formula.erase, Holds, ih]
  | box a ih => simp [Formula.erase, Holds, ih]
  | dia a ih => simp [Formula.erase, Holds, ih]

/-- α同値な式は、同じモデル、同じ解釈、同じ世界で、どちらも成り立つかどちらも成り立たない。 -/
theorem holds_alphaEq {a b : Formula} (h : a.alphaEq b = true) (ι : String → M.D) (env : List M.D)
    (w : M.W) : Holds M ι env w a ↔ Holds M ι env w b := by
  rw [← holds_erase ι env w a, ← holds_erase ι env w b, (Formula.alphaEq_iff a b).1 h]

/-! ## 代入 -/

theorem nth_insertAt_lt {α : Type} (x d : α) :
    ∀ (k i : Nat) (l : List α), k ≤ l.length → i < k → nth (insertAt k x l) i d = nth l i d
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, [], hk, _ => by simp at hk
  | _ + 1, 0, _ :: _, _, _ => by simp [insertAt, nth]
  | k + 1, i + 1, _ :: l, hk, h => by
    simp only [insertAt, nth]; exact nth_insertAt_lt x d k i l (by simp at hk; omega) (by omega)

theorem nth_insertAt_eq {α : Type} (x d : α) :
    ∀ (k : Nat) (l : List α), k ≤ l.length → nth (insertAt k x l) k d = x
  | 0, _, _ => by simp [insertAt, nth]
  | _ + 1, [], h => by simp at h
  | k + 1, _ :: l, h => by
    simp only [insertAt, nth]; exact nth_insertAt_eq x d k l (by simp at h; omega)

theorem nth_insertAt_gt {α : Type} (x d : α) :
    ∀ (k i : Nat) (l : List α), k ≤ l.length → k < i → nth (insertAt k x l) i d = nth l (i - 1) d
  | 0, i + 1, _, _, _ => by simp [insertAt, nth]
  | 0, 0, _, _, h => absurd h (Nat.lt_irrefl _)
  | _ + 1, _, [], h, _ => by simp at h
  | k + 1, i + 1, y :: l, hk, h => by
    simp only [insertAt, nth]
    cases i with
    | zero => omega
    | succ i =>
      rw [nth_insertAt_gt x d k (i + 1) l (by simp at hk; omega) (by omega)]
      simp [nth]
  | _ + 1, 0, _ :: _, _, h => absurd h (Nat.not_lt_zero _)

theorem eval_openAt (ι : String → M.D) (n : String) (k : Nat) (env : List M.D) (hk : k ≤ env.length)
    (t : Term) : (t.openAt k n).eval M ι env = t.eval M ι (insertAt k (ι n) env) := by
  cases t with
  | name m => simp [Term.openAt, Term.eval]
  | bvar i =>
    simp only [Term.openAt]
    by_cases hi : i = k
    · subst hi; simp [Term.eval, nth_insertAt_eq _ _ _ _ hk]
    · by_cases hlt : k < i
      · simp [hi, hlt, Term.eval, nth_insertAt_gt _ _ _ _ _ hk hlt]
      · simp [hi, hlt, Term.eval, nth_insertAt_lt _ _ _ _ _ hk (by omega : i < k)]

theorem holds_openAt (ι : String → M.D) (n : String) (a : Formula) :
    ∀ (k : Nat) (env : List M.D) (w : M.W), k ≤ env.length →
      (Holds M ι env w (a.openAt k n) ↔ Holds M ι (insertAt k (ι n) env) w a) := by
  induction a with
  | atom p args =>
    intro k env w hk
    simp only [Formula.openAt, Holds, List.map_map]
    have : (Term.eval M ι env ∘ Term.openAt k n) = Term.eval M ι (insertAt k (ι n) env) := by
      funext t; exact eval_openAt ι n k env hk t
    rw [this]
  | bot => intro k env w _; simp [Formula.openAt, Holds]
  | and a b iha ihb => intro k env w hk; simp [Formula.openAt, Holds, iha k env w hk, ihb k env w hk]
  | or a b iha ihb => intro k env w hk; simp [Formula.openAt, Holds, iha k env w hk, ihb k env w hk]
  | imp a b iha ihb => intro k env w hk; simp [Formula.openAt, Holds, iha k env w hk, ihb k env w hk]
  | all h a ih =>
    intro k env w hk
    simp only [Formula.openAt, Holds]
    exact forall_congr' fun d => by
      rw [ih (k + 1) (d :: env) w (by simp; omega)]; simp [insertAt]
  | ex h a ih =>
    intro k env w hk
    simp only [Formula.openAt, Holds]
    exact exists_congr fun d => by
      rw [ih (k + 1) (d :: env) w (by simp; omega)]; simp [insertAt]
  | box a ih =>
    intro k env w hk
    simp only [Formula.openAt, Holds]
    exact forall_congr' fun v => by rw [ih k env v hk]
  | dia a ih =>
    intro k env w hk
    simp only [Formula.openAt, Holds]
    exact exists_congr fun v => by rw [ih k env v hk]

/-- `a` を量化子の本体とする(`(all x a)` か `(ex x a)`)。A[n/x] が成り立つのは、x の値を n の値にして A が成り立つとき。 -/
theorem holds_instantiate (ι : String → M.D) (w : M.W) (a : Formula) (n : String) :
    Holds M ι [] w (a.instantiate n) ↔ Holds M ι [ι n] w a := by
  have := holds_openAt ι n a 0 [] w (Nat.le_refl _)
  simpa [Formula.instantiate, insertAt] using this

/-! ## 新しい名前 -/

theorem eval_update_fresh (ι : String → M.D) (n : String) (d : M.D) (env : List M.D) (t : Term)
    (h : n ∉ t.names) : t.eval M (update ι n d) env = t.eval M ι env := by
  cases t with
  | bvar => rfl
  | name m =>
    simp only [Term.names, List.mem_singleton] at h
    simp [Term.eval, update, Ne.symm h]

/-- 式に現れない名前 `n` の解釈を変えても、式が成り立つかは変わらない。 -/
theorem holds_update_fresh (ι : String → M.D) (n : String) (d : M.D) (a : Formula) (h : n ∉ a.names) :
    ∀ (env : List M.D) (w : M.W), Holds M (update ι n d) env w a ↔ Holds M ι env w a := by
  induction a with
  | atom p args =>
    intro env w
    simp only [Holds]
    have : args.map (Term.eval M (update ι n d) env) = args.map (Term.eval M ι env) := by
      apply List.map_congr_left
      intro t ht
      apply eval_update_fresh
      intro hn; apply h; simp only [Formula.names, List.mem_flatMap]; exact ⟨t, ht, hn⟩
    rw [this]
  | bot => intro env w; simp [Holds]
  | and a b iha ihb =>
    simp only [Formula.names, List.mem_append, not_or] at h
    intro env w; simp [Holds, iha h.1, ihb h.2]
  | or a b iha ihb =>
    simp only [Formula.names, List.mem_append, not_or] at h
    intro env w; simp [Holds, iha h.1, ihb h.2]
  | imp a b iha ihb =>
    simp only [Formula.names, List.mem_append, not_or] at h
    intro env w; simp [Holds, iha h.1, ihb h.2]
  | all _ a ih => intro env w; simp [Holds, ih h]
  | ex _ a ih => intro env w; simp [Holds, ih h]
  | box a ih => intro env w; simp [Holds, ih h]
  | dia a ih => intro env w; simp [Holds, ih h]

end CatdocArgue.Modal
