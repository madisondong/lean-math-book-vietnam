import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace LeanBook.Ch16

-- BEGIN: ch16-computation
example : (6 : ℕ) * 7 = 42 := rfl

example : ∀ i : Fin 4, i.val ^ 2 ≤ 9 := by decide

example : (6 : ℝ) * 7 = 42 := by norm_num
-- END: ch16-computation

-- BEGIN: ch16-fragments
example (x y : ℤ) (h : 3 * x + 2 ≤ 3 * y) : x < y := by
  omega

example (x y : ℝ) (h : 3 * x + 2 ≤ 3 * y) : x < y := by
  linarith

example (x y : ℝ) : (x + 2 * y) ^ 2 = x ^ 2 + 4 * x * y + 4 * y ^ 2 := by
  ring

example (x y : ℝ) : 2 * x * y ≤ x ^ 2 + y ^ 2 := by
  nlinarith [sq_nonneg (x - y)]
-- END: ch16-fragments

-- BEGIN: ch16-simplify
example (xs : List ℕ) : (xs ++ []).reverse.reverse = xs := by
  simp only [List.append_nil, List.reverse_reverse]

example (x y : ℝ) (h : x ≤ y) : x - y ≤ 0 :=
  sub_nonpos.mpr h
-- END: ch16-simplify

-- BEGIN: ch16-denominators
example (x : ℝ) (hx : x ≠ 2) : (x ^ 2 - 4) / (x - 2) = x + 2 := by
  have hden : x - 2 ≠ 0 := sub_ne_zero.mpr hx
  field_simp [hden]
  ring

example (x y : ℝ) (hy : y ≠ 0) (h : x / y = 5) : x = y * 5 := by
  field_simp [hy] at h
  linarith

example (x : ℝ) (hx : 0 < x) : 0 < x / (x ^ 2 + 1) := by
  positivity
-- END: ch16-denominators

-- BEGIN: ch16-names
#check @add_comm
#check @mul_assoc
#check @lt_of_le_of_lt
#check @sub_nonneg
#check @div_le_one
-- END: ch16-names

end LeanBook.Ch16
