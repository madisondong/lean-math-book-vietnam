import LeanBook.Ch18

set_option autoImplicit false

open LeanBook.Ch18

namespace Solutions.Ch18

-- 18.1. Chọn ε phụ thuộc vào x.
example (x : ℝ) (h : ∀ ε > 0, x ≤ ε) : x ≤ 0 := by
  by_contra! hx
  have hxhalf := h (x / 2) (half_pos hx)
  linarith

-- 18.2. Mốc chung bảo đảm ước lượng và đẳng thức số hạng.
theorem limit_of_eventual_agreement (s t : ℕ → ℝ) (a : ℝ) (hs : ConvergesTo s a)
    (hst : ∃ K : ℕ, ∀ n ≥ K, s n = t n) : ConvergesTo t a := by
  intro ε hε
  obtain ⟨K, hagree⟩ := hst
  obtain ⟨N, hbound⟩ := hs ε hε
  refine ⟨max K N, ?_⟩
  intro n hn
  rw [← hagree n ((le_max_left K N).trans hn)]
  exact hbound n ((le_max_right K N).trans hn)

-- 18.3. Dùng một nửa của giới hạn dương làm sai số.
theorem eventually_positive (s : ℕ → ℝ) (a : ℝ) (hs : ConvergesTo s a) (ha : 0 < a) :
    ∃ N : ℕ, ∀ n ≥ N, 0 < s n := by
  obtain ⟨N, hbound⟩ := hs (a / 2) (half_pos ha)
  refine ⟨N, ?_⟩
  intro n hn
  have hlower := (abs_lt.mp (hbound n hn)).1
  linarith

-- BEGIN: ch18-homework-check
#print axioms limit_of_eventual_agreement
#print axioms eventually_positive
-- END: ch18-homework-check

-- Bài đọc bổ sung. Dãy hằng kể từ một chỉ số có giới hạn.
theorem stationary_implies_convergent (s : ℕ → ℝ)
    (hs : ∃ a : ℝ, ∃ N : ℕ, ∀ n ≥ N, s n = a) : ∃ a, ConvergesTo s a := by
  obtain ⟨a, N, hN⟩ := hs
  exact ⟨a, limit_of_eventual_agreement (fun _ ↦ a) s a (convergesTo_const a)
    ⟨N, fun n hn ↦ (hN n hn).symm⟩⟩

end Solutions.Ch18
