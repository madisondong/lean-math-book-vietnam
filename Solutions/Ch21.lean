import LeanBook.Ch21
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

set_option autoImplicit false

namespace Solutions.Ch21

open Filter
open scoped Topology

-- 21.1. Mệnh đề hai chiều, áp dụng cho tự đồng cấu của V.
-- BEGIN: ch21-old-1-solution
example {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : V →ₗ[K] V) :
    Function.Injective f ↔ Function.Surjective f := by
  have hdim := f.finrank_range_add_finrank_ker
  rw [← LinearMap.ker_eq_bot, ← LinearMap.range_eq_top]
  constructor
  · intro hker
    rw [hker, finrank_bot, add_zero] at hdim
    exact Submodule.eq_top_of_finrank_eq hdim
  · intro hrange
    rw [hrange, finrank_top] at hdim
    have hzero : Module.finrank K (LinearMap.ker f) = 0 := by omega
    exact Submodule.finrank_eq_zero.mp hzero
-- END: ch21-old-1-solution

-- 21.2. Bézout cho l*k + m*n = 1. Điều kiện 0 < n xác định miền
-- bài toán, còn lập luận chia hết bên dưới đúng cả khi n = 0.
-- BEGIN: ch21-old-2-solution
theorem modular_inverse (k : ℤ) (n : ℕ) (_hn : 0 < n)
    (h : IsCoprime k (n : ℤ)) : ∃ l : ℤ, k * l ≡ 1 [ZMOD (n : ℤ)] := by
  obtain ⟨l, m, hbezout⟩ := h
  refine ⟨l, Int.modEq_iff_dvd.mpr ⟨m, ?_⟩⟩
  calc
    1 - k * l = (l * k + m * (n : ℤ)) - k * l := by rw [hbezout]
    _ = (n : ℤ) * m := by ring

example (k : ℤ) : k * 0 ≡ 1 [ZMOD (1 : ℤ)] :=
  Int.modEq_iff_dvd.mpr (one_dvd _)

example : (5 : ℤ) * 5 ≡ 1 [ZMOD (6 : ℤ)] := by decide
-- END: ch21-old-2-solution

-- 21.3. Đếm toàn bộ hai kiểu Fin để có một cặp trùng ảnh.
-- BEGIN: ch21-old-3-solution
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
-- END: ch21-old-3-solution

-- Homework 8, câu 2b: phát biểu gốc đã đúng.
-- BEGIN: ch21-old-4-solution
theorem compact_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hf : Continuous f) (K : Set X)
    (hK : IsCompact K) : IsCompact (f '' K) :=
  hK.image hf
-- END: ch21-old-4-solution

-- BEGIN: ch21-hw8-nat
theorem diagnostic_subtraction :
    ((1 : ℕ) - 2) ^ 2 ≠ 1 ^ 2 - 2 * 1 * 2 + 2 ^ 2 := by decide

example : ((3 : ℕ) - 2) ^ 2 ≠ 3 ^ 2 - 2 * 3 * 2 + 2 ^ 2 := by decide

theorem square_sub_int (m n : ℕ) :
    ((m : ℤ) - n) ^ 2 = (m : ℤ) ^ 2 - 2 * m * n + (n : ℤ) ^ 2 := by
  ring

example (m n : ℕ) (h : n ≤ m) : (m - n) ^ 2 + 2 * m * n = m ^ 2 + n ^ 2 := by
  zify [h]
  ring

-- END: ch21-hw8-nat

-- BEGIN: ch21-hw8-deriv
noncomputable def spike (x : ℝ) : ℝ := if x = 0 then 1 else 0

theorem deriv_spike (x : ℝ) : deriv spike x = 0 := by
  apply deriv_zero_of_frequently_const (c := 0)
  by_cases hx : x = 0
  · subst x
    apply Filter.Eventually.frequently
    filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ))
        (s := {0}ᶜ)] with y hy
    simpa [spike] using hy
  · have h : {0}ᶜ ∈ 𝓝 x :=
      isOpen_compl_singleton.mem_nhds (by simpa using hx)
    apply Filter.Eventually.frequently
    filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds h] with y hy
    simpa [spike] using hy

example : spike 0 ≠ spike 1 := by norm_num [spike]

theorem differentiable_constant (f : ℝ → ℝ) (hd : Differentiable ℝ f)
    (h : ∀ x, deriv f x = 0) (x y : ℝ) : f x = f y :=
  is_const_of_deriv_eq_zero hd h x y

-- END: ch21-hw8-deriv

-- BEGIN: ch21-hw8-tsum
theorem not_summable_ones : ¬ Summable (fun _ : ℕ ↦ (1 : ℝ)) := by
  intro h
  have : Finite ℕ := Finite.of_summable_const (by norm_num : 0 < (1 : ℝ)) h
  exact not_finite ℕ

example : ∃ a : ℕ → ℝ, (∀ n, 0 ≤ a n) ∧ (∑' n, a n) = 0 ∧ a 0 ≠ 0 :=
  ⟨fun _ => 1, fun _ => zero_le_one,
    tsum_eq_zero_of_not_summable not_summable_ones, one_ne_zero⟩

theorem all_zero_of_tsum_eq_zero (a : ℕ → ℝ) (hs : Summable a)
    (ha : ∀ n, 0 ≤ a n) (h : ∑' n, a n = 0) (n : ℕ) : a n = 0 := by
  have hn := hs.le_tsum n (fun i _ ↦ ha i)
  rw [h] at hn
  exact le_antisymm hn (ha n)

-- END: ch21-hw8-tsum

-- BEGIN: ch21-old-5-audit
#print axioms square_sub_int
#print axioms differentiable_constant
#print axioms all_zero_of_tsum_eq_zero
-- END: ch21-old-5-audit

-- BEGIN: ch21-hw8-maximum
theorem extreme_value (a b : ℝ) (hab : a ≤ b)
    (f : Set.Icc a b → ℝ) (hf : Continuous f) :
    ∃ x, ∀ y, f y ≤ f x := by
  let _ : CompactSpace (Set.Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hnonempty : (Set.univ : Set (Set.Icc a b)).Nonempty :=
    ⟨⟨a, le_rfl, hab⟩, Set.mem_univ _⟩
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMaxOn hnonempty hf.continuousOn
  exact ⟨x, fun y ↦ hx (Set.mem_univ y)⟩

example (a : ℝ) (f : Set.Icc a a → ℝ) : ∃ x, ∀ y, f y ≤ f x := by
  let x : Set.Icc a a := ⟨a, le_rfl, le_rfl⟩
  refine ⟨x, fun y => ?_⟩
  have hy : y = x := Subtype.ext (le_antisymm y.property.2 y.property.1)
  rw [hy]

example (a b : ℝ) (h : b < a) : IsEmpty (Set.Icc a b) :=
  ⟨fun x => (not_le_of_gt h) (x.property.1.trans x.property.2)⟩
-- END: ch21-hw8-maximum

-- BEGIN: ch21-ex-nilpotent-square
theorem c3_13 {R : Type*} [Ring R] (x : R) (hx : x ^ 2 = 0) :
    IsNilpotent x :=
  ⟨2, hx⟩

theorem cube_add_eq_zero {R : Type*} [Ring R] {x y : R}
    (hxy : Commute x y) (hx : x ^ 2 = 0) (hy : y ^ 2 = 0) :
    (x + y) ^ 3 = 0 :=
  hxy.add_pow_add_eq_zero_of_pow_eq_zero hx hy
-- END: ch21-ex-nilpotent-square

end Solutions.Ch21
