import LeanBook.Ch19

set_option autoImplicit false

namespace Solutions.Ch19

-- 19.1.
example {G : Type*} [Group G] (a b : G) : a⁻¹ * (a * b) = b :=
  inv_mul_cancel_left a b

example {G : Type*} [Group G] (a b c : G) (h : a * b = a * c) : b = c :=
  mul_left_cancel h

example {G : Type*} [Group G] (a b : G) : (a * b)⁻¹ = b⁻¹ * a⁻¹ :=
  mul_inv_rev a b

#synth AddCommGroup ℤ

-- 19.2. Nâng f x lên bậc của x sẽ được f 1 = 1.
example {G Q : Type*} [Group G] [Group Q] (f : G →* Q) (x : G) :
    orderOf (f x) ∣ orderOf x :=
  orderOf_map_dvd f x

-- 19.3. Ép kiểu là phép chèn đơn ánh.
example {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    Nat.card H ≤ Nat.card G :=
  Nat.card_le_card_of_injective (fun x : H ↦ (x : G)) Subtype.val_injective

-- Trong nhóm vô hạn, nhóm con tầm thường có số phần tử là 1.
-- Nat.card của nhóm lớn bằng 0, nên bất đẳng thức trên sẽ sai.
example {G : Type*} [Group G] [Infinite G] :
    ¬ Nat.card (⊥ : Subgroup G) ≤ Nat.card G := by
  rw [Nat.card_eq_zero_of_infinite (α := G), Subgroup.card_eq_one.mpr rfl]
  decide

end Solutions.Ch19
