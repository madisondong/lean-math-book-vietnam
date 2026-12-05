import LeanBook.Ch17
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

set_option autoImplicit false

open scoped BigOperators

namespace Solutions.Ch17

-- 17.1. Tìm theo dạng inf/sup cho hấp thụ và theo tên các phép
-- toán cho bổ đề trị tuyệt đối. Một cách kiểm tra độc lập dùng tam giác.
-- BEGIN: ch17-old-1-solution
#check inf_sup_self
#check abs_sub_abs_le_abs_add

example (A B : Set ℕ) : A ∩ (A ∪ B) = A := by
  change A ⊓ (A ⊔ B) = A
  exact inf_sup_self

example (a b : ℝ) : |a| - |b| ≤ |a + b| := abs_sub_abs_le_abs_add a b

example (a b : ℝ) : |a| - |b| ≤ |a + b| := by
  have h := abs_add_le (a + b) (-b)
  rw [add_neg_cancel_right, abs_neg] at h
  linarith
-- END: ch17-old-1-solution

-- 17.2. Min bị chặn trên bởi đối số trái. Trị tuyệt đối cố định
-- phần tử không âm. Tích của hai số dương là dương.
-- BEGIN: ch17-old-2-solution
example (a b : ℝ) : min a b ≤ a := min_le_left a b
example (a : ℝ) (ha : 0 ≤ a) : |a| = a := abs_of_nonneg ha
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 0 < a * b := mul_pos ha hb
-- END: ch17-old-2-solution

-- 17.3. Đưa 2 sang phải mỗi số hạng để dùng công thức tổng.
-- BEGIN: ch17-old-3-solution
example (n : ℕ) : (∑ i ∈ Finset.range n, 2 * i) = n * (n - 1) := by
  calc
    (∑ i ∈ Finset.range n, 2 * i) = ∑ i ∈ Finset.range n, i * 2 := by
      simp only [Nat.mul_comm 2]
    _ = (∑ i ∈ Finset.range n, i) * 2 := (Finset.sum_mul ..).symm
    _ = n * (n - 1) := Finset.sum_range_id_mul_two n
-- END: ch17-old-3-solution

-- 17.4. Với số mũ 0, kết quả luôn bằng 1, kể cả khi cơ số chẵn.
-- BEGIN: ch17-old-4-solution
example : Even (2 : ℕ) ∧ ¬ Even ((2 : ℕ) ^ 0) := by
  simp [Nat.even_iff]
-- END: ch17-old-4-solution

-- 17.5. BGSMath, Exercises3.lean, câu 2.7.
-- BEGIN: ch17-bgsmath-audit-square
theorem impossible_hypotheses (x : ℝ) (h2 : x < 1) (h3 : 1 < x) : False :=
  lt_asymm h2 h3

theorem a2_7 (x : ℝ) (h1 : 0 < x) (h2 : x < 1) : x ^ 2 < x := by
  simpa only [pow_two, mul_one] using mul_lt_mul_of_pos_left h2 h1

#print axioms a2_7
-- END: ch17-bgsmath-audit-square

end Solutions.Ch17
