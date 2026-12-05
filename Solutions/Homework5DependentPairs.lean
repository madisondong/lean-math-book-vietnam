import LeanBook.Ch11

set_option autoImplicit false

namespace Solutions.Homework5.DependentPairs

open LeanBook.Ch11 (BoolList toPSigma ofPSigma)

-- BEGIN: hw5b-witnesses
example : ∃ n : Nat, n + n = 6 := ⟨3, rfl⟩

example : {n : Nat // n + n = 6} := ⟨3, rfl⟩

example : Σ' n : Nat, n + n = 6 := ⟨3, rfl⟩

example : Σ A : Type, A := ⟨Nat, 3⟩

example : Σ n : Nat, BoolList n := ⟨2, ⟨[true, false], rfl⟩⟩
-- END: hw5b-witnesses

-- BEGIN: hw5b-universes
#check (∃ n : Nat, n + n = 6)
#check ({n : Nat // n + n = 6})
#check (Σ' n : Nat, n + n = 6)
#check (Σ A : Type, A)
#check (Σ n : Nat, BoolList n)
-- END: hw5b-universes

-- BEGIN: hw5b-families
/-- error: Type mismatch -/
#guard_msgs (error, drop info, substring := true) in
#check (Σ n : Nat, n + n = 6)

#check (Σ _ : Nat, Nat)
#check (Σ' _ : Nat, Nat)
#check (Σ _ : Nat, Type)
#check (Σ' _ : Nat, Type)
#check (Σ _ : Nat, Prop)
-- END: hw5b-families

-- BEGIN: hw5b-inverses
theorem ofPSigma_toPSigma {A : Type} {P : A → Prop} (a : {x : A // P x}) :
    ofPSigma (toPSigma a) = a := by
  cases a
  rfl

theorem toPSigma_ofPSigma {A : Type} {P : A → Prop} (a : Σ' x : A, P x) :
    toPSigma (ofPSigma a) = a := by
  cases a
  rfl
-- END: hw5b-inverses

-- BEGIN: hw5b-exists
theorem toExists {A : Type} {P : A → Prop} (a : {x : A // P x}) : ∃ x, P x :=
  ⟨a.val, a.property⟩

/-- recursor `Exists.casesOn` can only eliminate into `Prop` -/
#guard_msgs (error, substring := true) in
example {A : Type} {P : A → Prop} (h : ∃ x, P x) : {x : A // P x} :=
  match h with
  | ⟨x, hx⟩ => ⟨x, hx⟩

noncomputable def ofExists {A : Type} {P : A → Prop} (h : ∃ x, P x) : {x : A // P x} :=
  ⟨Classical.choose h, Classical.choose_spec h⟩

#print axioms ofExists
-- END: hw5b-exists

-- BEGIN: hw5b-no-witness
theorem exists_proofs_equal : (⟨0, trivial⟩ : ∃ _ : Nat, True) = ⟨1, trivial⟩ :=
  rfl

theorem no_witness (w : (∃ _ : Nat, True) → Nat) (hw : ∀ n h, w ⟨n, h⟩ = n) :
    False := by
  have h := congrArg w exists_proofs_equal
  exact Nat.zero_ne_one ((hw 0 True.intro).symm.trans (h.trans (hw 1 True.intro)))
-- END: hw5b-no-witness

-- BEGIN: hw5b-extensionality
theorem subtype_ext {A : Type} {P : A → Prop} (a b : {x : A // P x})
    (h : a.val = b.val) : a = b :=
  Subtype.ext h

theorem sigma_not_ext :
    (⟨2, ⟨[true, false], rfl⟩⟩ : Σ n : Nat, BoolList n) ≠ ⟨2, ⟨[false, true], rfl⟩⟩ := by
  intro h
  have hList := congrArg (fun u : Σ n : Nat, BoolList n ↦ u.2.val) h
  exact (by decide : ([true, false] : List Bool) ≠ [false, true]) hList
-- END: hw5b-extensionality

-- BEGIN: hw5b-equality
universe u v

theorem sigma_eq_iff_components {A : Type u} {B : A → Type v} (a b : Sigma B) :
    a = b ↔ a.1 = b.1 ∧ HEq a.2 b.2 := by
  constructor
  · intro h
    cases h
    exact ⟨rfl, HEq.rfl⟩
  · rintro ⟨h₁, h₂⟩
    exact Sigma.ext h₁ h₂

theorem psigma_eq_iff_components {A : Sort u} {B : A → Sort v}
    (a b : PSigma B) :
    a = b ↔ a.1 = b.1 ∧ HEq a.2 b.2 := by
  constructor
  · intro h
    cases h
    exact ⟨rfl, HEq.rfl⟩
  · rintro ⟨h₁, h₂⟩
    exact PSigma.ext h₁ h₂

theorem psigma_proof_ext {A : Sort u} {P : A → Prop} (a b : Σ' x : A, P x)
    (h : a.1 = b.1) : a = b := by
  obtain ⟨x, hx⟩ := a
  obtain ⟨y, hy⟩ := b
  change x = y at h
  cases h
  rfl
-- END: hw5b-equality

-- BEGIN: hw5b-signatures
set_option pp.universes true in
#check Exists
set_option pp.universes true in
#check Subtype
set_option pp.universes true in
#check Sigma
set_option pp.universes true in
#check PSigma
-- END: hw5b-signatures

end Solutions.Homework5.DependentPairs
