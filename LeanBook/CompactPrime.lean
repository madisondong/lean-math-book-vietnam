import Mathlib.Algebra.GCDMonoid.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Prime.Defs

set_option autoImplicit false

namespace LeanBook.CompactPrime

-- BEGIN: compact-prime-to-irreducible
/-- Primality for a multiplicative monoid without a specified zero. -/
def IsPrimeElement {M : Type*} [CommMonoid M] (p : M) : Prop :=
  ¬ IsUnit p ∧ ∀ a b : M, p ∣ a * b → p ∣ a ∨ p ∣ b

theorem unit_of_factor_dvd {M : Type*} [CancelCommMonoid M] {p a b : M}
    (h : p = a * b) (hd : p ∣ a) : IsUnit b := by
  obtain ⟨c, hc⟩ := hd
  have hcancel : a * 1 = a * (b * c) := by
    calc
      a * 1 = a := mul_one a
      _ = p * c := hc
      _ = a * (b * c) := by rw [h, mul_assoc]
  exact isUnit_iff_exists_inv.mpr ⟨c, (mul_left_cancel hcancel).symm⟩

theorem irreducible_of_isPrimeElement {M : Type*} [CancelCommMonoid M] {p : M}
    (hp : IsPrimeElement p) : Irreducible p := by
  refine ⟨hp.1, ?_⟩
  intro a b h
  have hd : p ∣ a * b := ⟨1, by rw [h, mul_one]⟩
  rcases hp.2 a b hd with ha | hb
  · exact Or.inr (unit_of_factor_dvd h ha)
  · exact Or.inl (unit_of_factor_dvd (h.trans (mul_comm a b)) hb)
-- END: compact-prime-to-irreducible

-- BEGIN: compact-prime-example-model
/-- The allowed natural exponents, with 1 omitted. -/
def Exponents : AddSubmonoid ℕ where
  carrier := {n | n = 0 ∨ 2 ≤ n}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro a b ha hb
    change a = 0 ∨ 2 ≤ a at ha
    change b = 0 ∨ 2 ≤ b at hb
    change a + b = 0 ∨ 2 ≤ a + b
    omega

instance : AddCancelCommMonoid Exponents where
  toAddCommMonoid := inferInstance
  add_left_cancel a b c h :=
    Subtype.ext (Nat.add_left_cancel
      (congrArg Subtype.val h : a.val + b.val = a.val + c.val))

abbrev PowerMonoid := Multiplicative Exponents

def t2 : PowerMonoid := Multiplicative.ofAdd ⟨2, Or.inr (by decide)⟩
def t3 : PowerMonoid := Multiplicative.ofAdd ⟨3, Or.inr (by decide)⟩
def t4 : PowerMonoid := Multiplicative.ofAdd ⟨4, Or.inr (by decide)⟩

def exponent (x : PowerMonoid) : ℕ := x.toAdd.val

theorem exponent_one : exponent (1 : PowerMonoid) = 0 := rfl

theorem exponent_mul (x y : PowerMonoid) :
    exponent (x * y) = exponent x + exponent y := rfl

theorem exponent_eq_zero_or_ge_two (x : PowerMonoid) :
    exponent x = 0 ∨ 2 ≤ exponent x := x.toAdd.property

example : CancelCommMonoid PowerMonoid := inferInstance
-- END: compact-prime-example-model

-- BEGIN: compact-prime-counterexample
private theorem isUnit_iff_exponent_zero (x : PowerMonoid) :
    IsUnit x ↔ exponent x = 0 := by
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hx
    have h := congrArg exponent hy
    rw [exponent_mul, exponent_one] at h
    omega
  · intro hx
    have h : x.toAdd = (1 : PowerMonoid).toAdd := Subtype.ext hx
    have h₁ : x = 1 := Multiplicative.toAdd.injective h
    rw [h₁]
    exact isUnit_one

theorem t2_irreducible : Irreducible t2 := by
  refine ⟨?_, ?_⟩
  · intro h
    have hzero := (isUnit_iff_exponent_zero t2).mp h
    exact (by decide : (2 : ℕ) ≠ 0) hzero
  · intro a b h
    have hab := congrArg exponent h
    rw [exponent_mul] at hab
    change 2 = exponent a + exponent b at hab
    have ha := exponent_eq_zero_or_ge_two a
    have hb := exponent_eq_zero_or_ge_two b
    suffices exponent a = 0 ∨ exponent b = 0 from
      this.imp (isUnit_iff_exponent_zero a).mpr (isUnit_iff_exponent_zero b).mpr
    omega

theorem t2_not_prime : ¬ IsPrimeElement t2 := by
  intro hp
  have hd : t2 ∣ t3 * t3 := ⟨t4, rfl⟩
  obtain ⟨c, hc⟩ := Or.elim (hp.2 t3 t3 hd) id id
  have h := congrArg exponent hc
  rw [exponent_mul] at h
  change 3 = 2 + exponent c at h
  have hcAllowed := exponent_eq_zero_or_ge_two c
  omega
-- END: compact-prime-counterexample

-- BEGIN: compact-prime-counterexample-result
example : Irreducible t2 ∧ ¬ IsPrimeElement t2 :=
  ⟨t2_irreducible, t2_not_prime⟩
-- END: compact-prime-counterexample-result

-- BEGIN: compact-prime-mathlib
example {R : Type*} [CommMonoidWithZero R] [IsCancelMulZero R] {p : R}
    (hp : Prime p) : Irreducible p := hp.irreducible

example {R : Type*} [CommMonoidWithZero R] [IsCancelMulZero R]
    [DecompositionMonoid R] {p : R} : Irreducible p ↔ Prime p :=
  irreducible_iff_prime

example {R : Type*} [CommMonoidWithZero R] [GCDMonoid R] {p : R} :
    Irreducible p ↔ Prime p := irreducible_iff_prime
-- END: compact-prime-mathlib

end LeanBook.CompactPrime
