import LeanBook.Ch19
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.SetTheory.Cardinal.Order

set_option autoImplicit false

namespace Solutions.Ch19

-- 19.1.
-- BEGIN: ch19-old-1-solution
example {G : Type*} [Group G] (a b : G) : a⁻¹ * (a * b) = b := by
  rw [← mul_assoc, inv_mul_cancel, one_mul]

example {G : Type*} [Group G] (a b c : G) (h : a * b = a * c) : b = c := by
  calc
    b = a⁻¹ * (a * b) := (inv_mul_cancel_left a b).symm
    _ = a⁻¹ * (a * c) := congrArg (fun x ↦ a⁻¹ * x) h
    _ = c := inv_mul_cancel_left a c

example {G : Type*} [Group G] (a b : G) : (a * b)⁻¹ = b⁻¹ * a⁻¹ := by
  have h : (b⁻¹ * a⁻¹) * (a * b) = 1 := calc
    _ = b⁻¹ * (a⁻¹ * (a * b)) := mul_assoc _ _ _
    _ = b⁻¹ * b := by rw [inv_mul_cancel_left]
    _ = 1 := inv_mul_cancel _
  exact inv_eq_of_mul_eq_one_left h

#synth AddCommGroup ℤ
-- END: ch19-old-1-solution

-- 19.2. Nâng f x lên bậc của x sẽ được f 1 = 1.
-- BEGIN: ch19-old-2-solution
example {G Q : Type*} [Group G] [Group Q] (f : G →* Q) (x : G) :
    orderOf (f x) ∣ orderOf x :=
  orderOf_map_dvd f x

example {G Q : Type*} [Group G] [Group Q] [Finite G] (f : G →* Q) (x : G) :
    orderOf (f x) ∣ Nat.card G := by
  let _ := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card]
  exact (orderOf_map_dvd f x).trans (orderOf_dvd_card (x := x))
-- END: ch19-old-2-solution

-- 19.3. Ép kiểu là phép chèn đơn ánh.
-- BEGIN: ch19-old-3-solution
example {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    Nat.card H ≤ Nat.card G :=
  Nat.card_le_card_of_injective (fun x : H ↦ (x : G)) Subtype.val_injective

example {G : Type*} [Group G] (H : Subgroup G) : Cardinal.mk H ≤ Cardinal.mk G :=
  Cardinal.mk_le_of_injective (f := fun x : H ↦ (x : G)) Subtype.val_injective

-- Trong nhóm vô hạn, nhóm con tầm thường có số phần tử là 1.
-- Nat.card của nhóm lớn bằng 0, nên bất đẳng thức trên sẽ sai.
example {G : Type*} [Group G] [Infinite G] :
    ¬ Nat.card (⊥ : Subgroup G) ≤ Nat.card G := by
  rw [Nat.card_eq_zero_of_infinite (α := G), Subgroup.card_eq_one.mpr rfl]
  decide

example : ¬ Nat.card (⊥ : Subgroup (Multiplicative ℤ)) ≤
    Nat.card (Multiplicative ℤ) := by
  rw [Nat.card_eq_zero_of_infinite (α := Multiplicative ℤ), Subgroup.card_eq_one.mpr rfl]
  decide
-- END: ch19-old-3-solution

namespace Homework6

-- 6–9. Phát biểu theo lớp kiểu của Mathlib.
-- BEGIN: ch19-old-4-solution
theorem inv_unique {G : Type*} [Group G] (a b : G) (h : b * a = 1) :
    b = a⁻¹ :=
  (inv_eq_of_mul_eq_one_left h).symm

theorem inv_inv {G : Type*} [Group G] (a : G) : (a⁻¹)⁻¹ = a :=
  _root_.inv_inv a

theorem inv_product {G : Type*} [Group G] (a b : G) : (a * b)⁻¹ = b⁻¹ * a⁻¹ :=
  mul_inv_rev a b

theorem mul_eq_iff {G : Type*} [Group G] (a b x : G) :
    a * x = b ↔ x = a⁻¹ * b := by
  rw [eq_inv_mul_iff_mul_eq]

theorem eq_mul_iff {G : Type*} [Group G] (a b y : G) :
    y * a = b ↔ y = b * a⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]
-- END: ch19-old-4-solution

-- BEGIN: ch19-semigroup-axioms
def IsGroup (S : Type*) [Semigroup S] : Prop :=
  ∃ e : S, (∀ a, e * a = a) ∧ (∀ a, a * e = a) ∧
    (∀ a, ∃ b, b * a = e ∧ a * b = e)

theorem group_of_left_axioms {S : Type*} [Semigroup S] (e : S)
    (he : ∀ a, e * a = a) (hi : ∀ a : S, ∃ b, b * a = e) : IsGroup S := by
  have both (a : S) : ∃ b, b * a = e ∧ a * b = e := by
    obtain ⟨b, hba⟩ := hi a
    obtain ⟨c, hcb⟩ := hi b
    refine ⟨b, hba, ?_⟩
    calc
      a * b = (c * b) * (a * b) := by rw [hcb, he]
      _ = c * ((b * a) * b) := by rw [mul_assoc c, mul_assoc b]
      _ = e := by rw [hba, he, hcb]
  refine ⟨e, he, ?_, both⟩
  intro a
  obtain ⟨b, hba, hab⟩ := both a
  rw [← hba, ← mul_assoc, hab, he]
-- END: ch19-semigroup-axioms

-- BEGIN: ch19-old-4-right
theorem group_of_right_axioms {S : Type*} [Semigroup S] (e : S)
    (he : ∀ a, a * e = a) (hi : ∀ a : S, ∃ b, a * b = e) : IsGroup S := by
  have hleft (a : Sᵐᵒᵖ) : MulOpposite.op e * a = a :=
    MulOpposite.unop_injective (he a.unop)
  have hinv (a : Sᵐᵒᵖ) : ∃ b, b * a = MulOpposite.op e := by
    obtain ⟨b, hb⟩ := hi a.unop
    exact ⟨MulOpposite.op b, MulOpposite.unop_injective hb⟩
  obtain ⟨u, hl, hr, h⟩ := group_of_left_axioms (MulOpposite.op e) hleft hinv
  refine ⟨u.unop, fun a ↦ congrArg MulOpposite.unop (hr (MulOpposite.op a)),
    fun a ↦ congrArg MulOpposite.unop (hl (MulOpposite.op a)), ?_⟩
  intro a
  obtain ⟨b, hb, hb'⟩ := h (MulOpposite.op a)
  exact ⟨b.unop, congrArg MulOpposite.unop hb', congrArg MulOpposite.unop hb⟩

theorem group_has_left_identity {S : Type*} [Semigroup S] (h : IsGroup S) :
    ∃ e : S, ∀ a, e * a = a := by
  obtain ⟨e, hl, _, _⟩ := h
  exact ⟨e, hl⟩

theorem group_has_right_identity {S : Type*} [Semigroup S] (h : IsGroup S) :
    ∃ e : S, ∀ a, a * e = a := by
  obtain ⟨e, _, hr, _⟩ := h
  exact ⟨e, hr⟩

theorem group_has_left_inverses {S : Type*} [Semigroup S] (h : IsGroup S)
    (e : S) (he : ∀ a, e * a = a) (a : S) : ∃ b, b * a = e := by
  obtain ⟨u, _, hu, hi⟩ := h
  have heu : e = u := (hu e).symm.trans (he u)
  obtain ⟨b, hb, _⟩ := hi a
  exact ⟨b, hb.trans heu.symm⟩

theorem group_has_right_inverses {S : Type*} [Semigroup S] (h : IsGroup S)
    (e : S) (he : ∀ a, a * e = a) (a : S) : ∃ b, a * b = e := by
  obtain ⟨u, hu, _, hi⟩ := h
  have heu : e = u := (hu e).symm.trans (he u)
  obtain ⟨b, _, hb⟩ := hi a
  exact ⟨b, hb.trans heu.symm⟩
-- END: ch19-old-4-right

-- BEGIN: ch19-old-4-solvability
theorem group_has_mul_solutions {S : Type*} [Semigroup S] (h : IsGroup S)
    (a b : S) : ∃ x, a * x = b := by
  obtain ⟨e, he, _, hi⟩ := h
  obtain ⟨i, _, hi⟩ := hi a
  exact ⟨i * b, by rw [← mul_assoc, hi, he]⟩

theorem group_has_solutions_mul {S : Type*} [Semigroup S] (h : IsGroup S)
    (a b : S) : ∃ y, y * a = b := by
  obtain ⟨e, _, he, hi⟩ := h
  obtain ⟨i, hi, _⟩ := hi a
  exact ⟨b * i, by rw [mul_assoc, hi, he]⟩

theorem group_of_solutions {S : Type*} [Semigroup S] [Nonempty S]
    (hl : ∀ a b : S, ∃ x, a * x = b) (hr : ∀ a b : S, ∃ y, y * a = b) :
    IsGroup S := by
  obtain ⟨t⟩ := ‹Nonempty S›
  obtain ⟨e, he⟩ := hr t t
  have hunit (a : S) : e * a = a := by
    obtain ⟨x, rfl⟩ := hl t a
    rw [← mul_assoc, he]
  exact group_of_left_axioms e hunit (fun a ↦ hr a e)

example {S : Type*} [Semigroup S] [IsEmpty S] :
    (∀ a b : S, ∃ x, a * x = b) ∧ (∀ a b : S, ∃ y, y * a = b) ∧ ¬ IsGroup S := by
  refine ⟨fun a _ ↦ isEmptyElim a, fun a _ ↦ isEmptyElim a, ?_⟩
  rintro ⟨e, _⟩
  exact isEmptyElim e
-- END: ch19-old-4-solvability

-- Mô hình Mathlib để đối chiếu với hai biểu diễn bên dưới.
abbrev D4 := DihedralGroup 4
abbrev rot90 : D4 := .r 1
abbrev reflectX : D4 := .sr 0

theorem rotation_four : rot90 ^ 4 = 1 := DihedralGroup.r_one_pow_n
theorem reflection_square : reflectX * reflectX = 1 := DihedralGroup.sr_mul_self 0
theorem reflection_conjugates_rotation : reflectX * rot90 * reflectX = rot90⁻¹ := by decide
theorem not_commutative : rot90 * reflectX ≠ reflectX * rot90 := by decide

namespace Square

inductive Vertex
  | v1 | v2 | v3 | v4
  deriving DecidableEq

def opposite : Vertex → Vertex
  | .v1 => .v3
  | .v2 => .v4
  | .v3 => .v1
  | .v4 => .v2

def rot90 : Vertex → Vertex
  | .v1 => .v4
  | .v2 => .v1
  | .v3 => .v2
  | .v4 => .v3

def reflectX : Vertex → Vertex
  | .v1 => .v4
  | .v2 => .v3
  | .v3 => .v2
  | .v4 => .v1

def oppositePerm : Equiv.Perm Vertex where
  toFun := opposite
  invFun := opposite
  left_inv v := by cases v <;> rfl
  right_inv v := by cases v <;> rfl

def Symmetry : Subgroup (Equiv.Perm Vertex) := Subgroup.centralizer {oppositePerm}

theorem mem_symmetry (f : Equiv.Perm Vertex) :
    f ∈ Symmetry ↔ ∀ v, f (opposite v) = opposite (f v) := by
  classical
  constructor
  · intro h v
    have hcomm := Subgroup.mem_centralizer_iff.mp h oppositePerm (Set.mem_singleton _)
    exact (congrArg (fun g : Equiv.Perm Vertex ↦ g v) hcomm).symm
  · intro h
    apply Subgroup.mem_centralizer_iff.mpr
    intro g hg
    rw [Set.mem_singleton_iff.mp hg]
    exact Equiv.ext fun v ↦ (h v).symm

def rotation : Equiv.Perm Vertex where
  toFun := rot90
  invFun := rot90 ∘ rot90 ∘ rot90
  left_inv v := by cases v <;> rfl
  right_inv v := by cases v <;> rfl

def reflection : Equiv.Perm Vertex where
  toFun := reflectX
  invFun := reflectX
  left_inv v := by cases v <;> rfl
  right_inv v := by cases v <;> rfl

abbrev D4 := ↥Symmetry

def rotationD4 : D4 :=
  ⟨rotation, (mem_symmetry _).mpr (fun v ↦ by cases v <;> rfl)⟩

def reflectionD4 : D4 :=
  ⟨reflection, (mem_symmetry _).mpr (fun v ↦ by cases v <;> rfl)⟩

theorem rotation_four : rotationD4 ^ 4 = 1 := by
  apply Subtype.ext
  exact Equiv.ext fun v ↦ by cases v <;> rfl

theorem reflection_square : reflectionD4 * reflectionD4 = 1 := by
  apply Subtype.ext
  exact Equiv.ext fun v ↦ by cases v <;> rfl

theorem reflection_conjugates_rotation :
    reflectionD4 * rotationD4 * reflectionD4 = rotationD4⁻¹ := by
  apply Subtype.ext
  exact Equiv.ext fun v ↦ by cases v <;> rfl

theorem not_commutative : rotationD4 * reflectionD4 ≠ reflectionD4 * rotationD4 := by
  intro h
  have hv := congrArg (fun f : D4 ↦ f.val Vertex.v1) h
  contradiction

end Square

namespace SquarePoint

-- BEGIN: ch19-old-5-coordinates
abbrev Vertex := Bool × Bool

def fromInductive : Square.Vertex → Vertex
  | .v1 => (false, true)
  | .v2 => (true, true)
  | .v3 => (true, false)
  | .v4 => (false, false)

def toInductive : Vertex → Square.Vertex
  | (false, true) => .v1
  | (true, true) => .v2
  | (true, false) => .v3
  | (false, false) => .v4

def opposite (p : Vertex) : Vertex := (!p.1, !p.2)
def rot90 (p : Vertex) : Vertex := (!p.2, p.1)
def reflectX (p : Vertex) : Vertex := (p.1, !p.2)

theorem toInductive_fromInductive (v : Square.Vertex) :
    toInductive (fromInductive v) = v := by cases v <;> rfl

theorem fromInductive_toInductive (v : Vertex) :
    fromInductive (toInductive v) = v := by
  obtain ⟨x, y⟩ := v
  cases x <;> cases y <;> rfl
-- END: ch19-old-5-coordinates

-- BEGIN: ch19-old-5-transport
theorem fromInductive_opposite (v : Square.Vertex) :
    fromInductive (Square.opposite v) = opposite (fromInductive v) := by
  cases v <;> rfl

theorem fromInductive_rot90 (v : Square.Vertex) :
    fromInductive (Square.rot90 v) = rot90 (fromInductive v) := by
  cases v <;> rfl

theorem fromInductive_reflectX (v : Square.Vertex) :
    fromInductive (Square.reflectX v) = reflectX (fromInductive v) := by
  cases v <;> rfl

def vertexEquiv : Square.Vertex ≃ Vertex where
  toFun := fromInductive
  invFun := toInductive
  left_inv := toInductive_fromInductive
  right_inv := fromInductive_toInductive

def Symmetry : Subgroup (Equiv.Perm Vertex) :=
  Square.Symmetry.map (Equiv.permCongrHom vertexEquiv).toMonoidHom

theorem mem_symmetry (f : Equiv.Perm Vertex) :
    f ∈ Symmetry ↔ ∀ p, f (opposite p) = opposite (f p) := by
  rw [Symmetry, Subgroup.mem_map_equiv, Square.mem_symmetry]
  let e := vertexEquiv
  have hop (v : Square.Vertex) : opposite (e v) = e (Square.opposite v) :=
    (fromInductive_opposite v).symm
  change (∀ v, e.symm.permCongr f (Square.opposite v) =
    Square.opposite (e.symm.permCongr f v)) ↔ _
  constructor
  · intro h p
    obtain ⟨v, rfl⟩ := e.surjective p
    simpa only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply, ← hop]
      using congrArg e (h v)
  · intro h v
    apply e.injective
    simpa only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply, ← hop]
      using h (e v)

abbrev D4 := ↥Symmetry

def symmetryEquiv : Square.D4 ≃* D4 :=
  (Equiv.permCongrHom vertexEquiv).subgroupMap Square.Symmetry
-- END: ch19-old-5-transport

-- BEGIN: ch19-old-5-solution
def rotationD4 : D4 := symmetryEquiv Square.rotationD4

def reflectionD4 : D4 := symmetryEquiv Square.reflectionD4

theorem rotation_four : rotationD4 ^ 4 = 1 := by
  simpa only [rotationD4, map_pow, map_one] using congrArg symmetryEquiv Square.rotation_four

theorem reflection_square : reflectionD4 * reflectionD4 = 1 := by
  simpa only [reflectionD4, map_mul, map_one] using congrArg symmetryEquiv Square.reflection_square

theorem reflection_conjugates_rotation :
    reflectionD4 * rotationD4 * reflectionD4 = rotationD4⁻¹ := by
  simpa only [reflectionD4, rotationD4, map_mul, map_inv] using
    congrArg symmetryEquiv Square.reflection_conjugates_rotation

theorem not_commutative : rotationD4 * reflectionD4 ≠ reflectionD4 * rotationD4 := by
  intro h
  apply Square.not_commutative
  apply symmetryEquiv.injective
  simpa only [rotationD4, reflectionD4, map_mul] using h

example : rot90 (reflectX (fromInductive .v1)) = (true, false) := rfl
example : reflectX (rot90 (fromInductive .v1)) = (false, true) := rfl

example : rot90 (reflectX (fromInductive .v1)) ≠
    reflectX (rot90 (fromInductive .v1)) := by decide

#check Solutions.Ch19.Homework6.rotation_four
#check Solutions.Ch19.Homework6.reflection_square
#check Solutions.Ch19.Homework6.reflection_conjugates_rotation
#check Solutions.Ch19.Homework6.not_commutative
-- END: ch19-old-5-solution

end SquarePoint

end Homework6

end Solutions.Ch19
