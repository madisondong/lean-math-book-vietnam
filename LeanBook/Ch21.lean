import Mathlib.Data.Nat.PrimeFin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.NumberTheory.Wilson
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.Push

set_option autoImplicit false

open scoped BigOperators

namespace LeanBook.Ch21

-- BEGIN: ch21-nilpotent-add
theorem nil_add {R : Type*} [CommRing R] {x y : R}
    (hx : IsNilpotent x) (hy : IsNilpotent y) : IsNilpotent (x + y) :=
  (Commute.all x y).isNilpotent_add hx hy
-- END: ch21-nilpotent-add

-- BEGIN: ch21-ideals
theorem exists_maximal_above {R : Type*} [CommRing R] {I : Ideal R}
    (hI : I ≠ ⊤) : ∃ J : Ideal R, J.IsMaximal ∧ I ≤ J :=
  Ideal.exists_le_maximal I hI

theorem quotient_is_field {R : Type*} [CommRing R] {I : Ideal R}
    (hI : I.IsMaximal) : IsField (R ⧸ I) :=
  (Ideal.Quotient.maximal_ideal_iff_isField_quotient I).mp hI
-- END: ch21-ideals

-- BEGIN: ch21-zorn
theorem exists_maximal_above' {R : Type*} [CommRing R] {I : Ideal R}
    (hI : I ≠ ⊤) : ∃ J : Ideal R, J.IsMaximal ∧ I ≤ J := by
  let proper : Set (Ideal R) := {J | J ≠ ⊤}
  have hupper (c : Set (Ideal R)) (hc : c ⊆ proper) (hord : IsChain (· ≤ ·) c)
      (K : Ideal R) (hK : K ∈ c) : ∃ J ∈ proper, ∀ L ∈ c, L ≤ J := by
    refine ⟨sSup c, ?_, fun _ hL ↦ le_sSup hL⟩
    change sSup c ≠ ⊤
    intro htop
    have h1 : (1 : R) ∈ sSup c := (Ideal.eq_top_iff_one _).mp htop
    rw [Submodule.mem_sSup_of_directed ⟨K, hK⟩ hord.directedOn] at h1
    obtain ⟨L, hL, h1L⟩ := h1
    exact hc hL ((Ideal.eq_top_iff_one L).mpr h1L)
  obtain ⟨J, hIJ, hJ⟩ := zorn_le_nonempty₀ proper hupper I hI
  refine ⟨J, ⟨⟨hJ.prop, fun K hJK ↦ ?_⟩⟩, hIJ⟩
  by_contra hK
  exact hJK.not_ge (hJ.le_of_ge hK hJK.le)

#print axioms exists_maximal_above'
-- END: ch21-zorn

-- BEGIN: ch21-rank-nullity
section

variable {K V W : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

theorem rank_nullity [FiniteDimensional K V] (f : V →ₗ[K] W) :
    Module.finrank K f.range + Module.finrank K f.ker = Module.finrank K V :=
  LinearMap.finrank_range_add_finrank_ker f

theorem injective_iff_surjective [FiniteDimensional K V] (f : V →ₗ[K] V) :
    Function.Injective f ↔ Function.Surjective f :=
  LinearMap.injective_iff_surjective

end
-- END: ch21-rank-nullity

-- BEGIN: ch21-shift
abbrev shift : (ℕ → ℚ) →ₗ[ℚ] (ℕ → ℚ) :=
  LinearMap.funLeft ℚ ℚ Nat.succ

theorem shift_surjective : Function.Surjective shift :=
  LinearMap.funLeft_surjective_of_injective ℚ ℚ Nat.succ Nat.succ_injective

theorem shift_not_injective : ¬ Function.Injective shift := by
  intro hinj
  let e : ℕ → ℚ := fun n ↦ if n = 0 then 1 else 0
  have hshift : shift e = shift 0 := by
    ext n
    simp [shift, e, LinearMap.funLeft_apply]
  have hzero := congrFun (hinj hshift) 0
  simp [e] at hzero
-- END: ch21-shift

-- BEGIN: ch21-fermat
theorem fermat (p : ℕ) [Fact p.Prime] (x : ZMod p) (hx : x ≠ 0) :
    x ^ (p - 1) = 1 :=
  ZMod.pow_card_sub_one_eq_one hx

theorem fermat_int (p : ℕ) (hp : p.Prime) (a : ℤ)
    (ha : ¬ a ≡ 0 [ZMOD p]) : a ^ (p - 1) ≡ 1 [ZMOD p] := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_eq_intCast_iff] at ha ⊢
  push_cast at ha ⊢
  exact fermat p _ ha
-- END: ch21-fermat

-- BEGIN: ch21-wilson
theorem wilson (p : ℕ) [Fact p.Prime] : ((p - 1).factorial : ZMod p) = -1 :=
  ZMod.wilsons_lemma p

theorem wilson_iff (n : ℕ) (hn : n ≠ 1) :
    n.Prime ↔ ((n - 1).factorial : ZMod n) = -1 :=
  Nat.prime_iff_fac_equiv_neg_one hn

theorem primes_infinite : {p : ℕ | p.Prime}.Infinite :=
  Nat.infinite_setOfPred_prime

theorem exists_prime_gt (n : ℕ) : ∃ p, p.Prime ∧ n < p :=
  primes_infinite.exists_gt n

theorem exists_prime_ge (n : ℕ) : ∃ p, n ≤ p ∧ p.Prime := by
  obtain ⟨p, hp, hn⟩ := exists_prime_gt n
  exact ⟨p, hn.le, hp⟩

theorem fermat_two_squares {p : ℕ} (hp : p.Prime) (h : p % 4 = 1) :
    ∃ a b : ℕ, a ^ 2 + b ^ 2 = p := by
  let _ : Fact p.Prime := ⟨hp⟩
  exact Nat.Prime.sq_add_sq (by omega)
-- END: ch21-wilson

-- BEGIN: ch21-finset
#eval ((Finset.range 10).filter (fun n ↦ n % 3 = 0)).card
#eval Fintype.card (Fin 6)
#eval ∑ i ∈ Finset.range 6, i
-- END: ch21-finset

end LeanBook.Ch21
