import Mathlib.Topology.Instances.Real.Lemmas

/-! Lời giải Chương 7. -/

namespace Solutions.Ch07

-- BEGIN: ch07-old-1-solution
example (A : Type) (P Q : A → Prop) :
    (∀ x : A, P x) ∧ (∀ x : A, Q x) → ∀ x : A, P x ∧ Q x :=
  fun h x => ⟨h.left x, h.right x⟩
-- END: ch07-old-1-solution

-- BEGIN: ch07-old-2-solution
example (A : Type) (P Q : A → Prop) :
    (∀ x : A, P x) ∨ (∀ x : A, Q x) → ∀ x : A, P x ∨ Q x :=
  fun h x => h.elim (fun hp => Or.inl (hp x)) (fun hq => Or.inr (hq x))
-- END: ch07-old-2-solution

-- BEGIN: ch07-old-3-solution
example (A B : Type) (R : A → B → Prop) :
    (∃ x : A, ∀ y : B, R x y) → ∀ y : B, ∃ x : A, R x y :=
  fun ⟨x, hx⟩ y => ⟨x, hx y⟩
-- END: ch07-old-3-solution

-- BEGIN: ch07-old-4-solution
example (A : Type) (P : A → Prop) :
    (¬ ∃ x : A, P x) ↔ (∀ x : A, ¬P x) :=
  Iff.intro
    (fun h x hx => h ⟨x, hx⟩)
    (fun h ⟨x, hx⟩ => h x hx)
-- END: ch07-old-4-solution

-- BEGIN: ch07-old-5-solution
example (A : Type) (P Q : A → Prop) :
    (∀ x : A, P x → Q x) → (∃ x : A, ¬Q x) → (∃ x : A, ¬P x) :=
  fun h ⟨x, hnq⟩ => ⟨x, fun hp => hnq (h x hp)⟩
-- END: ch07-old-5-solution

-- BEGIN: ch07-old-6-solution
open Set

def upperPlane : Set (ℝ × ℝ) := univ ×ˢ Ioi 0

theorem upperPlane_not : interior upperPlaneᶜ = univ ×ˢ Iio 0 := by
  simp only [upperPlane, compl_prod_eq_union, compl_univ, empty_prod, empty_union,
    compl_Ioi, interior_prod_eq, interior_univ, interior_Iic]

theorem upperPlane_not_not : interior (interior upperPlaneᶜ)ᶜ = upperPlane := by
  rw [upperPlane_not]
  simp only [compl_prod_eq_union, compl_univ, empty_prod, empty_union,
    compl_Iio, interior_prod_eq, interior_univ, interior_Ici, upperPlane]

theorem boundary_missing (x : ℝ) :
    (x, (0 : ℝ)) ∉ upperPlane ∪ interior upperPlaneᶜ := by
  rw [upperPlane_not]
  simp [upperPlane]
-- END: ch07-old-6-solution

-- BEGIN: ch07-old-7-solution
def investigationFormula (p : Prop) : Nat → Prop
  | 0 => p
  | 1 => ¬p
  | 2 => ¬¬p
  | n + 3 => investigationFormula p (n + 2) →
      investigationFormula p (n + 1) ∨ investigationFormula p n

theorem investigation_step (p : Prop) :
    ∀ n, investigationFormula p n → investigationFormula p (n + 2)
  | 0 => fun hp hnp => hnp hp
  | _ + 1 => fun h _ => Or.inl h

theorem investigation_classical (p : Prop) :
    ∀ n, investigationFormula p (n + 3)
  | 0 => fun _ => (Classical.em p).elim Or.inr Or.inl
  | 1 => fun _ => (Classical.em (¬p)).elim Or.inr Or.inl
  | n + 2 => fun _ => Or.inl (investigation_classical p n)

theorem investigation_classical_iff (p : Prop) (n : Nat) :
    investigationFormula p (n + 3) ↔ True :=
  ⟨fun _ => True.intro, fun _ => investigation_classical p n⟩
-- END: ch07-old-7-solution

-- BEGIN: ch07-old-7-finite
def ladderImp (u v : Fin 10 → Bool) (i : Fin 10) : Bool :=
  (List.finRange 10).all fun j =>
    !decide (i = j ∨ j.val + 2 ≤ i.val) || !u j || v j

def ladderFormula : Nat → Fin 10 → Bool
  | 0 => fun i => i == 0
  | 1 => ladderImp (ladderFormula 0) (fun _ => false)
  | 2 => ladderImp (ladderFormula 1) (fun _ => false)
  | n + 3 => ladderImp (ladderFormula (n + 2))
      (fun i => ladderFormula (n + 1) i || ladderFormula n i)

example : ladderFormula 9 6 = true ∧ ladderFormula 7 6 = false := by decide
-- END: ch07-old-7-finite

end Solutions.Ch07
