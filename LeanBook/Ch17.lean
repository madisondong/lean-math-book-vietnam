import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

open scoped BigOperators

namespace LeanBook.Ch17

-- BEGIN: ch17-search
example (m n : ℕ) (h : m < n) : m + 1 ≤ n := by exact?
example (x : ℝ) (hx : 0 < x) : x ≠ 0 := by apply?
example (n : ℕ) : n + 0 = n := by rw?
example (n : ℕ) : n + 0 + 0 = n := by simp?

example (m n : ℕ) (h : m < n) : m + 1 ≤ n :=
  Nat.succ_le_of_lt h

example (x : ℝ) (hx : 0 < x) : x ≠ 0 :=
  ne_of_gt hx

example (x : ℝ) (hx : 0 < x) : x ≠ 0 := by hint
-- END: ch17-search

-- BEGIN: ch17-signature
#check @sub_pos
#check @sub_nonpos
#check @sub_neg
#check @abs_add_le

example (x y : ℝ) (h : x ≤ y) : x - y ≤ 0 :=
  sub_nonpos.mpr h
-- END: ch17-signature

-- BEGIN: ch17-sqrt-search
example : ¬ ∀ x : ℝ, Real.sqrt x ^ 2 = x := by
  intro h
  have hneg := h (-1)
  have hroot : Real.sqrt (-1) = 0 :=
    Real.sqrt_eq_zero_of_nonpos (by norm_num)
  rw [hroot] at hneg
  norm_num at hneg

example (x : ℝ) (hx : 0 ≤ x) : Real.sqrt x ^ 2 = x :=
  Real.sq_sqrt hx
-- END: ch17-sqrt-search

-- BEGIN: ch17-squares
theorem commute_of_square_eq_one {G : Type*} [Group G]
    (hsq : ∀ x : G, x * x = 1) (a b : G) : a * b = b * a := by
  have inv_eq_self (x : G) : x⁻¹ = x := by
    calc
      x⁻¹ = x⁻¹ * (x * x) := by rw [hsq, mul_one]
      _ = x := inv_mul_cancel_left x x
  calc
    a * b = (a * b)⁻¹ := (inv_eq_self (a * b)).symm
    _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
    _ = b * a := by rw [inv_eq_self b, inv_eq_self a]
-- END: ch17-squares

-- BEGIN: ch17-odd-sum
theorem sum_first_odds (n : ℕ) :
    (∑ i ∈ Finset.range n, (2 * i + 1)) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring
-- END: ch17-odd-sum

-- BEGIN: ch17-even-square
#check Nat.even_pow'

theorem even_square (n : ℕ) (hn : Even n) : Even (n ^ 2) := by
  refine (Nat.even_pow' ?_).mpr hn
  decide
-- END: ch17-even-square

namespace Predecessor

-- BEGIN: ch17-predecessor-axioms
def Known : Prop :=
  ∀ n : ℕ, ∃ m : ℕ, m + 1 = n

theorem new_result (h : Known) : (2 : ℕ) + 2 = 5 := by
  obtain ⟨m, hm⟩ := h 0
  omega

#print Known
#print axioms new_result
-- END: ch17-predecessor-axioms

-- BEGIN: ch17-predecessor-statements
theorem not_known : ¬ Known := by
  intro h
  obtain ⟨m, hm⟩ := h 0
  omega

def KnownFixed : Prop :=
  ∀ n : ℕ, 0 < n → ∃ m : ℕ, m + 1 = n

theorem known_fixed : KnownFixed := by
  intro n hn
  exact ⟨n - 1, by omega⟩
-- END: ch17-predecessor-statements

end Predecessor

end LeanBook.Ch17
