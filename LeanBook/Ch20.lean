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
