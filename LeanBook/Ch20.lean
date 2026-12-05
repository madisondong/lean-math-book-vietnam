import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Tactic.Abel
import LeanBook.Ch19

set_option autoImplicit false

namespace LeanBook.Ch20

-- BEGIN: ch20-axioms
#print axioms LeanBook.Ch19.comm_of_cyclic_center_quotient
#print axioms Subgroup.center
#print axioms QuotientGroup.Quotient.group
-- END: ch20-axioms

-- BEGIN: ch20-quotient-induction
theorem comm_of_cyclic_center_quotient'' {G : Type*} [Group G]
    (h : IsCyclic (G ⧸ Subgroup.center G)) (a b : G) : a * b = b * a := by
  obtain ⟨q, hq⟩ := h.exists_generator
  induction q using QuotientGroup.induction_on with
  | H g =>
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hq a)
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hq b)
    rw [← QuotientGroup.mk_zpow, QuotientGroup.eq] at hm hn
    have hz := Subgroup.mem_center_iff.mp hm
    have hw := Subgroup.mem_center_iff.mp hn
    have ha : a = g ^ m * ((g ^ m)⁻¹ * a) := (mul_inv_cancel_left _ _).symm
    have hb : b = g ^ n * ((g ^ n)⁻¹ * b) := (mul_inv_cancel_left _ _).symm
    generalize (g ^ m)⁻¹ * a = z at ha hz
    generalize (g ^ n)⁻¹ * b = w at hb hw
    subst ha hb
    exact (LeanBook.Ch19.commute_of_central_factors g z w m n
      (fun x ↦ (hz x).symm) (fun x ↦ (hw x).symm)).eq

#print axioms comm_of_cyclic_center_quotient''
-- END: ch20-quotient-induction

-- BEGIN: ch20-factor-axioms
theorem commute_of_central_powers {G : Type*} [Group G] (g : G)
    (h : ∀ a : G, ∃ m : ℤ, ∃ z : G, (∀ x : G, Commute z x) ∧ a = g ^ m * z)
    (a b : G) : a * b = b * a := by
  obtain ⟨m, z, hz, rfl⟩ := h a
  obtain ⟨n, w, hw, rfl⟩ := h b
  exact (LeanBook.Ch19.commute_of_central_factors g z w m n hz hw).eq

#print axioms commute_of_central_powers
-- END: ch20-factor-axioms

-- BEGIN: ch20-lagrange
noncomputable def cosetCoordinates {G : Type*} [Group G] (H : Subgroup G) :
    G ≃ (G ⧸ H) × H := by
  let representative : G ⧸ H → G := fun q ↦ q.out
  have repClass (q : G ⧸ H) : (representative q : G ⧸ H) = q :=
    QuotientGroup.out_eq' q
  have factorMem (g : G) : (representative (g : G ⧸ H))⁻¹ * g ∈ H :=
    QuotientGroup.eq.mp (repClass (g : G ⧸ H))
  have sameClass (q : G ⧸ H) (x : H) :
      ((representative q * x : G) : G ⧸ H) = q := by
    refine (QuotientGroup.eq.mpr ?_).trans (repClass q)
    rw [mul_inv_rev, inv_mul_cancel_right]
    exact H.inv_mem x.property
  refine
    { toFun := fun g ↦ ⟨g, ⟨(representative (g : G ⧸ H))⁻¹ * g, factorMem g⟩⟩
      invFun := fun p ↦ representative p.1 * p.2
      left_inv := fun g ↦ mul_inv_cancel_left (representative (g : G ⧸ H)) g
      right_inv := ?_ }
  rintro ⟨q, x⟩
  refine Prod.ext (sameClass q x) (Subtype.ext ?_)
  change (representative ((representative q * x : G) : G ⧸ H))⁻¹ *
    (representative q * x) = x
  rw [sameClass q x, inv_mul_cancel_left]

theorem lagrange {G : Type*} [Group G] (H : Subgroup G) :
    Nat.card H ∣ Nat.card G := by
  rw [Nat.card_congr (cosetCoordinates H), Nat.card_prod]
  exact dvd_mul_left _ _
-- END: ch20-lagrange

-- BEGIN: ch20-cauchy
theorem cyclic_of_prime_card {G : Type*} [Group G] {p : ℕ}
    (hp : p.Prime) (hcard : Nat.card G = p) : IsCyclic G := by
  let _ : Fact p.Prime := ⟨hp⟩
  exact isCyclic_of_prime_card hcard

theorem cauchy {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hdiv : p ∣ Nat.card G) : ∃ g : G, orderOf g = p := by
  let _ : Fact p.Prime := ⟨hp⟩
  exact exists_prime_orderOf_dvd_card' p hdiv
-- END: ch20-cauchy

-- BEGIN: ch20-prime-stepwise
theorem cyclic_of_prime_card' {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    (hcard : Nat.card G = p) : IsCyclic G := by
  have : Finite G := Nat.finite_of_card_ne_zero (hcard ▸ hp.ne_zero)
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (hcard ▸ hp.one_lt)
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have hdvd := lagrange (Subgroup.zpowers g)
  rw [hcard] at hdvd
  rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
  · have hmem : g ∈ Subgroup.zpowers g := Subgroup.mem_zpowers g
    rw [Subgroup.card_eq_one.mp h1, Subgroup.mem_bot] at hmem
    exact (hg hmem).elim
  · have htop : Subgroup.zpowers g = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (hp'.trans hcard.symm)
    exact isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g, htop⟩
-- END: ch20-prime-stepwise

open Equiv.Perm in
theorem cauchy' {G : Type*} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]
    (hG : p ∣ Nat.card G) : ∃ g : G, orderOf g = p := by
  let _ : Fintype G := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card] at hG
  let X := vectorsProdEqOne G p
  let rot (k : ℕ) (v : X) := VectorsProdEqOne.rotate v k
  have hcard : p ∣ Fintype.card X := by
    rw [VectorsProdEqOne.card]
    exact hG.trans (dvd_pow_self _ (Nat.sub_ne_zero_of_lt hp.out.one_lt))
  have hrot (i j : ℕ) (v : X) : rot j (rot i v) = rot (i + j) v :=
    VectorsProdEqOne.rotate_rotate v i j
  have hround (v : X) : rot p v = v := VectorsProdEqOne.rotate_length v
  let σ : Equiv.Perm X :=
    { toFun := rot 1
      invFun := rot (p - 1)
      left_inv := fun v ↦ by rw [hrot, Nat.add_sub_cancel' hp.out.one_lt.le, hround]
      right_inv := fun v ↦ by rw [hrot, Nat.sub_add_cancel hp.out.one_lt.le, hround] }
  have hpow (k : ℕ) (v : X) : (σ ^ k) v = rot k v := by
    induction k generalizing v with
    | zero => exact (VectorsProdEqOne.rotate_zero v).symm
    | succ k ih =>
      rw [pow_succ, Equiv.Perm.mul_apply, ih]
      change rot k (rot 1 v) = rot (k + 1) v
      rw [hrot, Nat.add_comm 1 k]
  have hσ : σ ^ p ^ 1 = 1 := Equiv.ext fun v ↦ by
    rw [pow_one, hpow, hround]
    rfl
  let v₀ : X := ⟨List.Vector.replicate p 1, (List.prod_replicate p 1).trans (one_pow p)⟩
  have hv₀ : σ v₀ = v₀ := Subtype.ext (Subtype.ext (List.rotate_replicate (1 : G) p 1))
  obtain ⟨v, hv, hvne⟩ := exists_fixed_point_of_prime' hcard hσ hv₀
  have hlist : v.1.1.rotate 1 = v.1.1 := congrArg (fun w : X ↦ w.1.1) hv
  obtain ⟨g, hg⟩ := List.rotate_one_eq_self_iff_eq_replicate.mp hlist
  rw [v.1.2] at hg
  refine ⟨g, orderOf_eq_prime ?_ ?_⟩
  · have hprod : v.1.1.prod = 1 := v.2
    simpa only [hg, List.prod_replicate] using hprod
  · intro hg1
    apply hvne
    exact Subtype.ext (Subtype.ext (by rw [hg, hg1]; rfl))


-- BEGIN: ch20-isomorphism
theorem first_iso {G Q : Type*} [Group G] [Group Q] (f : G →* Q) :
    Nonempty (G ⧸ f.ker ≃* f.range) :=
  ⟨QuotientGroup.quotientKerEquivRange f⟩
-- END: ch20-isomorphism

-- BEGIN: ch20-ideals
section

variable {R : Type*} [CommRing R] (I : Ideal R)

#check I.IsMaximal
#check I.IsPrime
#check R ⧸ I
#check Ideal.span {(2 : R)}

example : I ≠ ⊤ ↔ (1 : R) ∉ I :=
  Ideal.ne_top_iff_one I

end
-- END: ch20-ideals

-- BEGIN: ch20-boolean
theorem comm_of_idempotent {B : Type*} [Ring B]
    (hid : ∀ x : B, x * x = x) (a b : B) : a * b = b * a := by
  have hz (x : B) : x + x = 0 := by
    have hx := hid (x + x)
    rw [add_mul, mul_add, hid x] at hx
    exact add_eq_left.mp hx
  have hab : a * b + b * a = 0 := by
    have h := hid (a + b)
    rw [add_mul, mul_add, mul_add, hid a, hid b] at h
    apply add_left_cancel (a := a + b)
    calc
      a + b + (a * b + b * a) = a + a * b + (b * a + b) := by abel
      _ = a + b + 0 := by simpa only [add_zero] using h
  calc
    a * b = a * b + (b * a + b * a) := by rw [hz, add_zero]
    _ = (a * b + b * a) + b * a := by rw [add_assoc]
    _ = b * a := by rw [hab, zero_add]
-- END: ch20-boolean

-- BEGIN: ch20-monoid
inductive LeftZero
  | unit | red | blue
  deriving DecidableEq

instance : Monoid LeftZero where
  one := .unit
  mul x y := match x with
    | .unit => y
    | .red => .red
    | .blue => .blue
  one_mul _ := rfl
  mul_one x := by cases x <;> rfl
  mul_assoc x y z := by cases x <;> rfl

theorem all_idempotent (x : LeftZero) : x * x = x := by
  cases x <;> rfl

theorem not_commutative :
    LeftZero.red * LeftZero.blue ≠ LeftZero.blue * LeftZero.red := by
  decide
-- END: ch20-monoid

end LeanBook.Ch20
