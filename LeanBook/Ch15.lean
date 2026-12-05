import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

namespace LeanBook.Ch15

-- BEGIN: ch15-simp
example (a : Nat) : a + 0 + 0 = a := by simp
example (a : Nat) : 0 + a = a := by simp?
example (a : Nat) : 0 + a = a := by simp only [Nat.zero_add]
-- END: ch15-simp

-- BEGIN: ch15-induction
theorem zero_add' (n : Nat) : 0 + n = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem zero_add'' : (n : Nat) → 0 + n = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (zero_add'' n)

example (n : Nat) : n = 0 ∨ ∃ k, n = k + 1 := by
  cases n with
  | zero => exact Or.inl rfl
  | succ k => exact Or.inr ⟨k, rfl⟩
-- END: ch15-induction

-- BEGIN: ch15-structure
example (a b : ℝ) (hab : a ≤ 2 * b) (hb : b ≤ 3) : a ≤ 6 := by
  have hmul : 2 * b ≤ 2 * 3 := by linarith
  show a ≤ 6
  calc
    a ≤ 2 * b := hab
    _ ≤ 2 * 3 := hmul
    _ = 6 := by norm_num

example (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  constructor <;> assumption

example (p q r : Prop) : (p ∨ q) → r → (p ∧ r) ∨ (q ∧ r) := by
  rintro (hp | hq) hr
  · exact Or.inl ⟨hp, hr⟩
  · exact Or.inr ⟨hq, hr⟩

example (P : Nat → Prop) (h : ∀ n, P n) : P 3 ∧ P 5 := by
  refine ⟨?_, ?_⟩
  · exact h 3
  · specialize h 5
    exact h
-- END: ch15-structure

-- BEGIN: ch15-classical
example (p q : Prop) (h : ¬ p → q) : p ∨ q := by
  classical
  by_cases hp : p
  · exact Or.inl hp
  · exact Or.inr (h hp)

example (p : Prop) (h : ¬ ¬ p) : p := by
  classical
  by_contra hp
  exact h hp

example (P : Nat → Prop) (h : ¬ ∀ n, P n) : ∃ n, ¬ P n := by
  push Not at h
  exact h
-- END: ch15-classical

-- BEGIN: ch15-automation
example (a b : Nat) (h : a < b) : a + 1 ≤ b := by omega
example : (7 : Nat) ∣ 343 := by decide
example : (2 : ℝ) + 2 = 4 := by norm_num
example (x y : ℝ) (hx : x < 2) (hy : y < 3) : x + y < 5 := by linarith
example (x : ℝ) (hx : 1 < x) : 1 < x ^ 2 := by nlinarith
-- END: ch15-automation

end LeanBook.Ch15
