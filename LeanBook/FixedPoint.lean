import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace LeanBook.FixedPoint

open Set

-- BEGIN: project-fixed-statement
def Statement : Prop :=
  ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) →
    MapsTo f (Icc 0 1) (Icc 0 1) →
    ∃ c ∈ Icc (0 : ℝ) 1, f c = c
-- END: project-fixed-statement

-- BEGIN: project-fixed-tests
example : ¬ ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) →
    ∃ c ∈ Icc (0 : ℝ) 1, f c = c := by
  intro h
  obtain ⟨c, _, hc⟩ := h (fun x => x + 1) (by fun_prop)
  linarith

example : ¬ ∀ f : ℝ → ℝ, MapsTo f (Icc 0 1) (Icc 0 1) →
    ∃ c ∈ Icc (0 : ℝ) 1, f c = c := by
  intro h
  let f (x : ℝ) : ℝ := if x < 1 / 2 then 1 else 0
  have hmaps : MapsTo f (Icc 0 1) (Icc 0 1) := by
    intro x _
    unfold f
    split <;> norm_num
  obtain ⟨c, _, hc⟩ := h f hmaps
  unfold f at hc
  split at hc <;> linarith
-- END: project-fixed-tests

-- BEGIN: project-fixed-conditional
def IVT : Prop :=
  ∀ g : ℝ → ℝ, ContinuousOn g (Icc 0 1) →
    g 1 ≤ 0 → 0 ≤ g 0 → ∃ c ∈ Icc (0 : ℝ) 1, g c = 0

theorem main_of_ivt (h : IVT) : Statement := by
  intro f hf hmaps
  let g (x : ℝ) : ℝ := f x - x
  have hg : ContinuousOn g (Icc 0 1) := hf.sub continuousOn_id
  have h0 : 0 ≤ g 0 := by
    simpa [g] using (hmaps (left_mem_Icc.mpr zero_le_one)).1
  have h1 : g 1 ≤ 0 :=
    sub_nonpos.mpr (hmaps (right_mem_Icc.mpr zero_le_one)).2
  obtain ⟨c, hc, hgc⟩ := h g hg h1 h0
  exact ⟨c, hc, sub_eq_zero.mp hgc⟩
-- END: project-fixed-conditional

-- BEGIN: project-fixed-proof
theorem ivt : IVT := by
  intro g hg h1 h0
  have hmem : (0 : ℝ) ∈ Icc (g 1) (g 0) := ⟨h1, h0⟩
  exact intermediate_value_Icc' zero_le_one hg hmem

theorem main : Statement := main_of_ivt ivt

#print axioms main
-- END: project-fixed-proof

end LeanBook.FixedPoint
