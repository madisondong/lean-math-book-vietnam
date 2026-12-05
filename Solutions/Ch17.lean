import LeanBook.Ch17
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

set_option autoImplicit false

open scoped BigOperators

namespace Solutions.Ch17

-- 17.1. Tìm theo dạng inf/sup cho hấp thụ và theo tên các phép
-- toán cho bổ đề trị tuyệt đối. Một cách kiểm tra độc lập dùng tam giác.
example (A B : Set ℕ) : A ∩ (A ∪ B) = A := inf_sup_self

example (a b : ℝ) : |a| - |b| ≤ |a + b| := abs_sub_abs_le_abs_add a b

example (a b : ℝ) : |a| - |b| ≤ |a + b| := by
  have h := abs_add_le (a + b) (-b)
  rw [add_neg_cancel_right, abs_neg] at h
  linarith

-- 17.2. Min bị chặn trên bởi đối số trái. Trị tuyệt đối cố định
-- phần tử không âm. Tích của hai số dương là dương.
example (a b : ℝ) : min a b ≤ a := min_le_left a b
example (a : ℝ) (ha : 0 ≤ a) : |a| = a := abs_of_nonneg ha
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 0 < a * b := mul_pos ha hb

-- 17.3. Đưa 2 sang phải mỗi số hạng để dùng công thức tổng.
example (n : ℕ) : (∑ i ∈ Finset.range n, 2 * i) = n * (n - 1) := by
  calc
    (∑ i ∈ Finset.range n, 2 * i) = ∑ i ∈ Finset.range n, i * 2 := by
      simp only [Nat.mul_comm 2]
    _ = (∑ i ∈ Finset.range n, i) * 2 := (Finset.sum_mul ..).symm
    _ = n * (n - 1) := Finset.sum_range_id_mul_two n

-- 17.4. Với số mũ 0, kết quả luôn bằng 1, kể cả khi cơ số chẵn.
example : Even (2 : ℕ) ∧ ¬ Even ((2 : ℕ) ^ 0) := by
  simp [Nat.even_iff]

end Solutions.Ch17
