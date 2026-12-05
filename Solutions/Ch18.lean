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
example (s t : ℕ → ℝ) (a : ℝ) (hs : ConvergesTo s a)
    (hst : ∃ K : ℕ, ∀ n ≥ K, s n = t n) : ConvergesTo t a := by
  intro ε hε
  obtain ⟨K, hagree⟩ := hst
  obtain ⟨N, hbound⟩ := hs ε hε
  refine ⟨max K N, ?_⟩
  intro n hn
  rw [← hagree n ((le_max_left K N).trans hn)]
  exact hbound n ((le_max_right K N).trans hn)

-- 18.3. Dùng một nửa của giới hạn dương làm sai số.
example (s : ℕ → ℝ) (a : ℝ) (hs : ConvergesTo s a) (ha : 0 < a) :
    ∃ N : ℕ, ∀ n ≥ N, 0 < s n := by
  obtain ⟨N, hbound⟩ := hs (a / 2) (half_pos ha)
  refine ⟨N, ?_⟩
  intro n hn
  have hlower := (abs_lt.mp (hbound n hn)).1
  linarith

end Solutions.Ch18
