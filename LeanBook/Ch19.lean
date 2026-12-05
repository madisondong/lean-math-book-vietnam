import Mathlib.GroupTheory.SpecificGroups.Cyclic

set_option autoImplicit false

namespace LeanBook.Ch19

-- BEGIN: ch19-subgroups
section

variable {G : Type*} [Group G] (H K : Subgroup G)

#check H ⊓ K
#check H ⊔ K
#check (⊥ : Subgroup G)
#check (⊤ : Subgroup G)
#check Subgroup.zpowers
#check Subgroup.center G
#check H.Normal
#check (H : Type _)

example (x y : H) : (x : G) * (y : G) ∈ H :=
  H.mul_mem x.property y.property

end
-- END: ch19-subgroups

-- BEGIN: ch19-homomorphisms
section

variable {G Q : Type*} [Group G] [Group Q] (f : G →* Q)

#check f.ker
#check f.range

example : (↑f : G → Q) = f.toFun := rfl

example (x : G) : x ∈ f.ker ↔ f x = 1 :=
  MonoidHom.mem_ker

theorem ker_normal : f.ker.Normal := by
  constructor
  intro x hx g
  rw [MonoidHom.mem_ker] at hx ⊢
  rw [map_mul, map_mul, hx, mul_one, map_inv, mul_inv_cancel]

theorem kernel_normal : f.ker.Normal := ker_normal f

end
-- END: ch19-homomorphisms

-- BEGIN: ch19-quotient
section

variable {G : Type*} [Group G] (N : Subgroup G) [N.Normal]

#check (QuotientGroup.mk' N : G →* G ⧸ N)
#check (QuotientGroup.mk : G → G ⧸ N)
#synth Group (G ⧸ N)
#check orderOf
#check Nat.card G

theorem comm_of_cyclic_center_quotient {G : Type*} [Group G]
    (h : IsCyclic (G ⧸ Subgroup.center G)) (a b : G) : a * b = b * a := by
  let _ := h
  have hcomm := isMulCommutative_of_isCyclic_quotient_center_self G
  exact hcomm.is_comm.comm a b

end
-- END: ch19-quotient

-- BEGIN: ch19-central-factors
theorem commute_of_central_factors {G : Type*} [Group G] (g z w : G) (m n : ℤ)
    (hz : ∀ x, Commute z x) (hw : ∀ x, Commute w x) :
    Commute (g ^ m * z) (g ^ n * w) :=
  ((Commute.zpow_zpow_self g m n).mul_right (hw _).symm).mul_left
    ((hz _).mul_right (hz _))

theorem comm_of_cyclic_center_quotient' {G : Type*} [Group G]
    (h : IsCyclic (G ⧸ Subgroup.center G)) (a b : G) : a * b = b * a := by
  obtain ⟨q, hq⟩ := h.exists_generator
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hq a)
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hq b)
  rw [← QuotientGroup.mk_zpow, QuotientGroup.eq] at hm hn
  set z := (g ^ m)⁻¹ * a
  set w := (g ^ n)⁻¹ * b
  have hz (x : G) : Commute z x := (Subgroup.mem_center_iff.mp hm x).symm
  have hw (x : G) : Commute w x := (Subgroup.mem_center_iff.mp hn x).symm
  have ha : a = g ^ m * z := (mul_inv_cancel_left _ _).symm
  have hb : b = g ^ n * w := (mul_inv_cancel_left _ _).symm
  clear_value z w
  rw [ha, hb]
  exact (commute_of_central_factors g z w m n hz hw).eq
-- END: ch19-central-factors

end LeanBook.Ch19
