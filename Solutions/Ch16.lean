import LeanBook.Ch16
import Mathlib.Tactic.NormNum.Prime

set_option autoImplicit false

namespace Solutions.Ch16

-- 16.1. Đẳng thức đầu là đẳng thức đa thức, đẳng thức sau dùng luật hợp thành.
-- BEGIN: ch16-old-1-solution
example (x : ℝ) : (x - 1) * (x ^ 2 + x + 1) = x ^ 3 - 1 := by ring
example (f : ℕ → ℕ) : id ∘ f = f := by rfl
-- END: ch16-old-1-solution

-- 16.2. Đưa giả thiết về đẳng thức tuyến tính.
-- BEGIN: ch16-old-2-solution
example (x y : ℝ) (hy : y ≠ 0) (hxy : x / y = 3) (hsum : x + y = 8) :
    y = 2 := by
  field_simp [hy] at hxy
  linarith

example (u : ℝ) (h : u ^ 2 ≠ 1) : u ≠ 1 := by
  intro heq
  subst u
  exact h (by norm_num)
-- END: ch16-old-2-solution

-- 16.3.
-- BEGIN: ch16-old-3-solution
#check @add_le_add
#check @sub_nonneg
#check @le_of_lt
#check @abs_of_nonneg
#check @mul_comm
#check @ne_of_gt
#check @min_le_left
#check @mul_pos
-- END: ch16-old-3-solution

-- 16.4. Từ (a-b)² ≥ 0, ab = 1 và a+b > 0, loại a+b < 2.
-- BEGIN: ch16-old-4-solution
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a * b = 1) :
    2 ≤ a + b := by
  by_contra! h
  have hpos : 0 < a + b := add_pos ha hb
  nlinarith [sq_nonneg (a - b), mul_pos (sub_pos.mpr h) (show 0 < 2 + (a + b) by linarith)]
-- END: ch16-old-4-solution

-- 16.5. Tương ứng: có bình phương, phép tính thực, phương trình trên ℝ,
-- bất đẳng thức có dùng giả thiết. Mỗi dạng có một cách chứng minh trực tiếp.
-- BEGIN: ch16-old-5-solution
example (x y : ℝ) : 0 ≤ (x + y) ^ 2 := sq_nonneg _
example : (2 : ℝ) + 2 = 4 := by norm_num
example (x : ℝ) (hx : 2 * x = 6) : x = 3 := by linarith
example (x y : ℝ) (h : x ≤ y) : x + 1 ≤ y + 1 := by linarith
-- END: ch16-old-5-solution

-- 16.6. Khử mẫu trong đẳng thức phụ trước khi dùng positivity.
-- Chỉ đưa bình phương không âm cho nlinarith chưa cung cấp quan hệ
-- x * (1 / x) = 1. Ở bài 16.4, quan hệ tích bằng 1 có sẵn trong giả thiết.
-- BEGIN: ch16-old-6-solution
example (x : ℝ) (hx : 0 < x) : 2 ≤ x + 1 / x := by
  apply sub_nonneg.mp
  have heq : x + 1 / x - 2 = (x - 1) ^ 2 / x := by
    field_simp [hx.ne']
    ring
  rw [heq]
  positivity

example (a b c : ℝ) : a * b + b * c + c * a ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
-- END: ch16-old-6-solution

-- 16.7. `decide` tính thể hiện quyết định mặc định. Mô-đun
-- NormNum.Prime cho `norm_num` một cách dựng chứng minh số nguyên tố.
-- BEGIN: ch16-old-7-solution
example : Nat.Prime 104729 := by norm_num
-- END: ch16-old-7-solution

-- 16.8. BGSMath, Exercises2.lean, câu 3.4.
-- BEGIN: ch16-bgsmath-reciprocal
theorem not_fixed_reciprocal :
    ¬ ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∀ M : ℝ, M < 1 / x := by
  rintro ⟨x, _, h⟩
  exact lt_irrefl (1 / x) (h (1 / x))

theorem reciprocal_unbounded :
    ∀ M : ℝ, ∃ x ∈ Set.Ioo (0 : ℝ) 1, M < 1 / x := by
  intro M
  let t : ℝ := max M 0 + 2
  have ht : 1 < t := by
    dsimp [t]
    linarith [le_max_right M (0 : ℝ)]
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  have hMt : M < t := by
    dsimp [t]
    linarith [le_max_left M (0 : ℝ)]
  refine ⟨1 / t, ⟨one_div_pos.mpr ht0, ?_⟩, ?_⟩
  · exact (div_lt_iff₀ ht0).mpr (by simpa only [one_mul] using ht)
  · simpa only [one_div_one_div] using hMt
-- END: ch16-bgsmath-reciprocal

end Solutions.Ch16
