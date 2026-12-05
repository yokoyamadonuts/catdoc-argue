import CatdocArgue.Modal.SemanticsLemmas
import CatdocArgue.Modal.Parse

/-! Kripke 意味論の確かめ(計画3 Task 2)。ここの `example` と `theorem` は `lake build` で型検査される。

小さなモデル `two`:世界は `false` と `true` の2つ。到達関係は `false → true` と `true → true`。定義域は `Bool`。
`P` は世界 `true` でだけ成り立ち、`(Q d)` は `d = true` のときだけ成り立つ。 -/

namespace Test.SemanticsTest
open CatdocArgue.Modal

def two : Model where
  W := Bool
  R := fun _ v => v = true
  D := Bool
  inhabited := ⟨false⟩
  P := fun p w args => (p = "P" ∧ w = true) ∨ (p = "Q" ∧ args = [true])

def ι0 : String → Bool := fun _ => false

/-- `false` から行けるのは `true` だけなので、`false` で □P が成り立つ。 -/
example : Holds two ι0 [] false (.box (.atom "P" [])) := by
  intro v hv; exact Or.inl ⟨rfl, hv⟩

/-- `false` で P は成り立たない。 -/
example : ¬ Holds two ι0 [] false (.atom "P" []) := by
  intro h; rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> simp_all

/-- `false` で ◇P が成り立つ。 -/
example : Holds two ι0 [] false (.dia (.atom "P" [])) := ⟨true, rfl, Or.inl ⟨rfl, rfl⟩⟩

/-- ∃x (Q x) は成り立ち、∀x (Q x) は成り立たない。 -/
example : Holds two ι0 [] false (.ex "x" (.atom "Q" [.bvar 0])) :=
  ⟨true, Or.inr ⟨rfl, rfl⟩⟩

example : ¬ Holds two ι0 [] false (.all "x" (.atom "Q" [.bvar 0])) := by
  intro h
  rcases h false with ⟨h1, _⟩ | ⟨_, h2⟩
  · simp at h1
  · exact absurd (List.head_eq_of_cons_eq h2) (by show ¬ (false = true); decide)

/-- `two` は反射律を満たさない(`false` から `false` に行けない)。 -/
example : ¬ two.InClass .T := fun h => by have := h false; simp [two] at this

/-- S5 のクラスに入ることは、反射律、推移律、対称律の3つと同値。 -/
theorem inClass_S5_iff (M : Model) :
    M.InClass .S5 ↔ (∀ w, M.R w w) ∧ (∀ w v u, M.R w v → M.R v u → M.R w u) ∧ (∀ w v, M.R w v → M.R v w) :=
  Iff.rfl

/-- α同値な式は同じところで成り立つ。 -/
example (M : Model) (ι : String → M.D) (w : M.W) :
    Holds M ι [] w (.all "x" (.atom "P" [.bvar 0])) ↔ Holds M ι [] w (.all "y" (.atom "P" [.bvar 0])) :=
  holds_alphaEq rfl ι [] w

/-- 代入:(Q x)[a/x] が成り立つのは、x を a の値にして (Q x) が成り立つとき。 -/
example (M : Model) (ι : String → M.D) (w : M.W) :
    Holds M ι [] w ((Formula.atom "Q" [.bvar 0]).instantiate "a") ↔ Holds M ι [ι "a"] w (.atom "Q" [.bvar 0]) :=
  holds_instantiate ι w _ "a"

def all : IO (List (String × Bool)) := pure [("semantics_examples_typecheck", true)]

end Test.SemanticsTest
