import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Solutions.Ch15

example (f : Nat → Nat) (h : ∀ n, f n ≤ n) : f 3 + f 5 ≤ 8 := by
  have h3 := h 3
  have h5 := h 5
  omega

theorem and_or_distrib (p q r : Prop) :
    (p ∨ q) ∧ r ↔ (p ∧ r) ∨ (q ∧ r) := by
  constructor
  · rintro ⟨hp | hq, hr⟩
    · exact Or.inl ⟨hp, hr⟩
    · exact Or.inr ⟨hq, hr⟩
  · rintro (⟨hp, hr⟩ | ⟨hq, hr⟩)
    · exact ⟨Or.inl hp, hr⟩
    · exact ⟨Or.inr hq, hr⟩

example (x : ℝ) (hx : 0 < x) : 0 < x ∧ x ≤ x + 1 ∧ 0 ≤ x ^ 2 + 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> first | exact hx | positivity | linarith

example (x : ℝ) (hx : 0 < x) : 0 < x ∧ x ≤ x + 1 ∧ 0 ≤ x ^ 2 + 1 := by
  refine ⟨?_, ?_, ?_⟩
  · exact hx
  · linarith
  · positivity

end Solutions.Ch15
