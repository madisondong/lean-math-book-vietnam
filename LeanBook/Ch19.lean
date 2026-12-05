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
#check H.Normal

example (x y : H) : (x : G) * (y : G) ∈ H :=
  H.mul_mem x.property y.property

end
-- END: ch19-subgroups

-- BEGIN: ch19-homomorphisms
section

variable {G Q : Type*} [Group G] [Group Q] (f : G →* Q)

#check f.ker
#check f.range

example (x : G) : x ∈ f.ker ↔ f x = 1 :=
  MonoidHom.mem_ker

theorem kernel_normal : f.ker.Normal := by
  constructor
  intro x hx g
  rw [MonoidHom.mem_ker] at hx ⊢
  rw [map_mul, map_mul, hx, mul_one, map_inv, mul_inv_cancel]

end
-- END: ch19-homomorphisms

-- BEGIN: ch19-quotient
section

variable {G : Type*} [Group G] (N : Subgroup G) [N.Normal]

#check (QuotientGroup.mk' N : G →* G ⧸ N)
#synth Group (G ⧸ N)

theorem comm_of_cyclic_center_quotient {G : Type*} [Group G]
    (h : IsCyclic (G ⧸ Subgroup.center G)) (a b : G) : a * b = b * a := by
  let _ := h
  have hcomm := isMulCommutative_of_isCyclic_quotient_center_self G
  exact hcomm.is_comm.comm a b

end
-- END: ch19-quotient

end LeanBook.Ch19
