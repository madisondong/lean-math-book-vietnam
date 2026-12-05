import LeanBook.Ch20
import LeanBook.CompactPrime
import Mathlib.GroupTheory.PGroup
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Tactic.Group

set_option autoImplicit false

namespace Solutions.Ch20

-- 20.1. Song ánh là dữ liệu; đẳng thức số phần tử là một mệnh đề.
-- BEGIN: ch20-old-1-solution
example {G : Type*} [Group G] (H : Subgroup G) :
    Nat.card G = Nat.card (G ⧸ H) * Nat.card H := by
  rw [Nat.card_congr (LeanBook.Ch20.cosetCoordinates H), Nat.card_prod]

example {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    Nat.card H ≤ Nat.card G := by
  have hdvd : Nat.card H ∣ Nat.card G := by
    rw [Nat.card_congr (LeanBook.Ch20.cosetCoordinates H), Nat.card_prod]
    exact dvd_mul_left _ _
  exact Nat.le_of_dvd Nat.card_pos hdvd
-- END: ch20-old-1-solution

-- BEGIN: ch20-old-1-infinite
example : ¬ (Nat.card (⊥ : Subgroup (Multiplicative ℤ)) ≤
    Nat.card (Multiplicative ℤ)) := by
  rw [Subgroup.card_bot, Nat.card_eq_zero_of_infinite]
  exact Nat.not_succ_le_zero 0

example {G : Type*} [Group G] (H : Subgroup G) :
    Cardinal.mk H ≤ Cardinal.mk G :=
  Cardinal.mk_le_of_injective (Subtype.val_injective : Function.Injective ((↑) : H → G))
-- END: ch20-old-1-infinite

-- 20.2. Thương theo tâm là cyclic; đẳng thức cấp đã loại trường hợp vô hạn.
-- BEGIN: ch20-old-2-solution
example {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    (hcard : Nat.card G = p ^ 2) (a b : G) : a * b = b * a := by
  let _ : Fact p.Prime := ⟨hp⟩
  exact LeanBook.Ch19.comm_of_cyclic_center_quotient
    (IsPGroup.cyclic_center_quotient_of_card_eq_prime_sq hcard) a b
-- END: ch20-old-2-solution

-- 20.3. Tách mỗi phần tử thành tích một lập phương và một bình phương.
-- BEGIN: ch20-old-3-solution
theorem squares_cubes_commute {G : Type*} [Group G]
    (hs : ∀ x y : G, Commute (x ^ 2) (y ^ 2))
    (hc : ∀ x y : G, Commute (x ^ 3) (y ^ 3))
    (a b : G) : Commute a b := by
  have decompose (g : G) : g = g ^ 3 * (g⁻¹) ^ 2 := by group
  have mixed (x y : G) : Commute (x ^ 2) (y ^ 3) := by
    let u := x ^ 2
    let v := y ^ 3
    let t := u * v * u⁻¹ * v⁻¹
    have asSquares : t = x ^ 2 * (v * x⁻¹ * v⁻¹) ^ 2 := by
      rw [conj_pow]
      dsimp [t, u]
      group
    have asCubes : t = (u * y * u⁻¹) ^ 3 * (y⁻¹) ^ 3 := by
      rw [conj_pow]
      dsimp [t, v]
      group
    have central (g : G) : Commute t g := by
      have onSquare : Commute t ((g⁻¹) ^ 2) := by
        rw [asSquares]
        exact (hs x g⁻¹).mul_left (hs _ g⁻¹)
      have onCube : Commute t (g ^ 3) := by
        rw [asCubes]
        exact (hc _ g).mul_left (hc _ g)
      exact (decompose g).symm ▸ onCube.mul_right onSquare
    have tv : t * v = u * v * u⁻¹ := by dsimp [t]; group
    have tu : t⁻¹ * u = v * u * v⁻¹ := by dsimp [t]; group
    have htwo : t ^ 2 = 1 := by
      apply mul_right_cancel (b := v ^ 2)
      rw [one_mul, ← (central v).mul_pow, tv, conj_pow, (hs x v).eq,
        mul_inv_cancel_right]
    have hthree : t⁻¹ ^ 3 = 1 := by
      apply mul_right_cancel (b := u ^ 3)
      rw [one_mul, ← (central u).inv_left.mul_pow, tu, conj_pow, ← (hc u y).eq,
        mul_inv_cancel_right]
    have hinv : t⁻¹ = 1 := by
      calc
        t⁻¹ = t⁻¹ ^ 3 * t ^ 2 := by group
        _ = 1 := by rw [hthree, htwo, mul_one]
    have hone := inv_eq_one.mp hinv
    rw [hone, one_mul] at tv
    change u * v = v * u
    calc
      u * v = (u * v * u⁻¹) * u := by group
      _ = v * u := congrArg (· * u) tv.symm
  have ab := ((hc a b).mul_right (mixed b⁻¹ a).symm).mul_left
    ((mixed a⁻¹ b).mul_right (hs a⁻¹ b⁻¹))
  exact (decompose a).symm ▸ (decompose b).symm ▸ ab
-- END: ch20-old-3-solution

-- BEGIN: sol-compact-gcd-spec
structure isGCD {R : Type*} [CommMonoid R] (a b d : R) : Prop where
  dvd_left : d ∣ a
  dvd_right : d ∣ b
  dvd_of_common : ∀ {c}, c ∣ a → c ∣ b → c ∣ d

theorem gcd_spec {R : Type*} [CommMonoidWithZero R] [GCDMonoid R]
    (a b : R) : isGCD a b (gcd a b) :=
  ⟨gcd_dvd_left a b, gcd_dvd_right a b, fun ha hb => dvd_gcd ha hb⟩
-- END: sol-compact-gcd-spec

-- BEGIN: sol-compact-prime-from-gcd
theorem prime_of_irreducible_using_gcd {R : Type*}
    [CommMonoidWithZero R] [GCDMonoid R] {p : R} (hp : Irreducible p) :
    Prime p := by
  refine ⟨hp.ne_zero, hp.not_isUnit, ?_⟩
  intro a b hab
  have hd := gcd_spec p a
  by_cases hu : IsUnit (gcd p a)
  · have hrel : IsRelPrime p a := by
      intro c hcp hca
      exact isUnit_of_dvd_unit (hd.dvd_of_common hcp hca) hu
    exact Or.inr (hrel.dvd_of_dvd_mul_left hab)
  · have hAssoc := (hp.dvd_iff.mp hd.dvd_left).resolve_left hu
    exact Or.inl (hAssoc.dvd.trans hd.dvd_right)
-- END: sol-compact-prime-from-gcd

end Solutions.Ch20
