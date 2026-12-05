import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace Solutions.Ch15

-- BEGIN: ch15-old-1-solution
example (f : Nat → Nat) (h : ∀ n, f n ≤ n) : f 3 + f 5 ≤ 8 := by
  have h3 := h 3
  have h5 := h 5
  omega
-- END: ch15-old-1-solution

-- BEGIN: ch15-old-2-solution
theorem and_or_distrib (p q r : Prop) :
    (p ∨ q) ∧ r ↔ (p ∧ r) ∨ (q ∧ r) := by
  constructor
  · rintro ⟨hp | hq, hr⟩
    · exact Or.inl ⟨hp, hr⟩
    · exact Or.inr ⟨hq, hr⟩
  · rintro (⟨hp, hr⟩ | ⟨hq, hr⟩)
    · exact ⟨Or.inl hp, hr⟩
    · exact ⟨Or.inr hq, hr⟩
-- END: ch15-old-2-solution

-- BEGIN: ch15-old-3-solution
example (x : ℝ) (hx : 0 < x) : 0 < x ∧ x ≤ x + 1 ∧ 0 ≤ x ^ 2 + 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> first | exact hx | positivity | linarith

example (x : ℝ) (hx : 0 < x) : 0 < x ∧ x ≤ x + 1 ∧ 0 ≤ x ^ 2 + 1 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals try exact hx
  · linarith
  · positivity
-- END: ch15-old-3-solution

-- Homework 7, câu 3.
-- BEGIN: ch15-old-4-solution
example (p q : Prop) (h : p → q) : ¬ p ∨ q := by
  classical
  by_cases hp : p
  · exact Or.inr (h hp)
  · exact Or.inl hp
-- END: ch15-old-4-solution

-- Homework 7, câu 9 và 10.
-- BEGIN: ch15-old-5-solution
example (a b : ℤ) (ha : a % 2 = 1) (hb : b % 2 = 1) : (a + b) % 2 = 0 := by
  omega
-- END: ch15-old-5-solution

-- BEGIN: ch15-old-6-solution
example (n : ℕ) (hn : n ≠ 0) : ∃ k : ℕ, n = k + 1 := by
  cases n with
  | zero => exact (hn rfl).elim
  | succ k => exact ⟨k, rfl⟩
-- END: ch15-old-6-solution

-- Homework 7, câu 12. Hai đẳng thức viết lại có đối số khác nhau.
-- BEGIN: ch15-old-7-solution
example (f : ℕ → ℕ) (h : ∀ x, f x = 2 * x) : f (f 1) = 4 := by
  simp [h]

example (f : ℕ → ℕ) (h : ∀ x, f x = 2 * x) : f (f 1) = 4 := by
  rw [h (f 1), h 1]
-- END: ch15-old-7-solution

-- Homework 7, câu 14. Cho phép quan sát hạng chứng minh được elaborator dựng.
-- BEGIN: ch15-old-2-print
set_option pp.proofs true in
#print and_or_distrib
-- END: ch15-old-2-print

-- Homework 7, câu 16. Hai bất đẳng thức, sau đó là một đẳng thức số.
-- BEGIN: ch15-old-8-solution
example (a b : ℝ) (h1 : a ≤ 2 * b) (h2 : b ≤ 3) : a ≤ 6 := by
  calc
    a ≤ 2 * b := h1
    _ ≤ 2 * 3 := mul_le_mul_of_nonneg_left h2 (by norm_num)
    _ = 6 := by norm_num
-- END: ch15-old-8-solution

end Solutions.Ch15
