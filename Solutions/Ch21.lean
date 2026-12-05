import LeanBook.Ch21
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Solutions.Ch21

-- 21.1. Mệnh đề hai chiều, áp dụng cho tự đồng cấu của V.
example {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : V →ₗ[K] V) :
    Function.Injective f ↔ Function.Surjective f :=
  LinearMap.injective_iff_surjective

-- 21.2. Bézout cho l*k + m*n = 1. Điều kiện 0 < n xác định miền
-- bài toán, còn lập luận chia hết bên dưới đúng cả khi n = 0.
theorem modular_inverse (k : ℤ) (n : ℕ) (_hn : 0 < n)
    (h : IsCoprime k (n : ℤ)) : ∃ l : ℤ, k * l ≡ 1 [ZMOD (n : ℤ)] := by
  obtain ⟨l, m, hbezout⟩ := h
  refine ⟨l, Int.modEq_iff_dvd.mpr ⟨m, ?_⟩⟩
  calc
    1 - k * l = (l * k + m * (n : ℤ)) - k * l := by rw [hbezout]
    _ = (n : ℤ) * m := by ring

-- 21.3. Đếm toàn bộ hai kiểu Fin để có một cặp trùng ảnh.
example (n : ℕ) (f : Fin (n + 1) → Fin n) : ¬ Function.Injective f :=
  Fintype.not_injective_of_card_lt f (by simp)

example (n : ℕ) (hn : 0 < n) (f : Fin (n + 1) → ℤ) :
    ∃ i j, i ≠ j ∧ f i % (n : ℤ) = f j % (n : ℤ) := by
  let _ : NeZero n := ⟨hn.ne'⟩
  let g : Fin (n + 1) → ZMod n := fun i ↦ f i
  have hcard : Fintype.card (ZMod n) < Fintype.card (Fin (n + 1)) := by
    simp
  obtain ⟨i, j, hij, hsame⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard
  exact ⟨i, j, hij, (ZMod.intCast_eq_intCast_iff' (f i) (f j) n).mp hsame⟩

end Solutions.Ch21
