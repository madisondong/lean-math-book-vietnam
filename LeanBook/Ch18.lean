import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Use

set_option autoImplicit false

open Filter
open scoped Topology

namespace LeanBook.Ch18

-- BEGIN: ch18-audit
example (m n : ℕ) (h : m < n) : m - n = 0 := by omega

example (m n : ℤ) (h : m < n) : m - n < 0 := by omega

example (n : ℕ) (h : n < n) : (2 : ℕ) + 2 = 5 :=
  (Nat.lt_irrefl n h).elim
-- END: ch18-audit

-- BEGIN: ch18-definition
def ConvergesTo (s : ℕ → ℝ) (a : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |s n - a| < ε

theorem convergesTo_const (a : ℝ) : ConvergesTo (fun _ ↦ a) a := by
  intro ε hε
  use 0
  intro _ _
  simpa only [sub_self, abs_zero] using hε
-- END: ch18-definition

-- BEGIN: ch18-fixed-threshold
theorem fixed_threshold_iff {s : ℕ → ℝ} {a : ℝ} {N : ℕ} :
    (∀ ε > 0, ∀ n ≥ N, |s n - a| < ε) ↔ (∀ n ≥ N, s n = a) := by
  constructor
  · intro h n hn
    by_contra hne
    have hpos : 0 < |s n - a| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hbound := h (|s n - a|) hpos n hn
    exact (lt_irrefl _) hbound
  · intro h ε hε n hn
    simpa only [h n hn, sub_self, abs_zero] using hε
-- END: ch18-fixed-threshold

-- BEGIN: ch18-sum
theorem convergesTo_add {s t : ℕ → ℝ} {a b : ℝ}
    (hs : ConvergesTo s a) (ht : ConvergesTo t b) :
    ConvergesTo (fun n ↦ s n + t n) (a + b) := by
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  obtain ⟨N₁, hs'⟩ := hs (ε / 2) hhalf
  obtain ⟨N₂, ht'⟩ := ht (ε / 2) hhalf
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn
  have hsBound := hs' n ((le_max_left N₁ N₂).trans hn)
  have htBound := ht' n ((le_max_right N₁ N₂).trans hn)
  calc
    |s n + t n - (a + b)| = |(s n - a) + (t n - b)| := by
      rw [show s n + t n - (a + b) = (s n - a) + (t n - b) by ring]
    _ ≤ |s n - a| + |t n - b| := abs_add_le _ _
    _ < ε := by linarith
-- END: ch18-sum

-- BEGIN: ch18-congruence
example (s t : ℕ → ℝ) (a b : ℝ) (n : ℕ) :
    |(s + t) n - (a + b)| = |(s n - a) + (t n - b)| := by
  rw [Pi.add_apply]
  congr 1
  ring
-- END: ch18-congruence

-- BEGIN: ch18-translation
theorem convergesTo_add_const {s : ℕ → ℝ} {a : ℝ}
    (hs : ConvergesTo s a) (b : ℝ) :
    ConvergesTo (fun n ↦ s n + b) (a + b) :=
  convergesTo_add hs (convergesTo_const b)
-- END: ch18-translation

-- BEGIN: ch18-filter
theorem convergesTo_iff_tendsto (s : ℕ → ℝ) (a : ℝ) :
    ConvergesTo s a ↔ Tendsto s atTop (𝓝 a) := by
  rw [Metric.tendsto_atTop]
  simp only [ConvergesTo, Real.dist_eq]
-- END: ch18-filter

end LeanBook.Ch18
