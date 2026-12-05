/-! Chương 7. Lượng từ và mô hình tô pô của logic trực giác. -/

namespace LeanBook.Ch07

-- BEGIN: ch07-forall
example : (p : Prop) → p → p := fun _ hp => hp
example : ∀ p : Prop, p → p := fun _ hp => hp
example : ∀ p q : Prop, p → q → p := fun _ _ hp _ => hp

theorem forall_and_split {A : Type} {P Q : A → Prop} :
    (∀ x : A, P x ∧ Q x) → (∀ x : A, P x) ∧ (∀ x : A, Q x) :=
  fun h => ⟨fun x => (h x).left, fun x => (h x).right⟩
-- END: ch07-forall

-- BEGIN: ch07-exists
example : ∃ n : Nat, n + n = 4 := Exists.intro 2 rfl
example : ∃ n : Nat, n + n = 4 := ⟨2, rfl⟩

theorem exists_bool {P : Bool → Prop} : (∃ b : Bool, P b) → P true ∨ P false :=
  fun ⟨b, hb⟩ =>
    match b with
    | true => Or.inl hb
    | false => Or.inr hb
-- END: ch07-exists

-- BEGIN: ch07-order
theorem exists_forall_to_forall_exists {A B : Type} {R : A → B → Prop} :
    (∃ x : A, ∀ y : B, R x y) → ∀ y : B, ∃ x : A, R x y :=
  fun ⟨x, hx⟩ y => ⟨x, hx y⟩

example : ∀ b : Bool, ∃ a : Bool, a = b := fun b => ⟨b, rfl⟩

theorem no_uniform_bool : ¬ (∃ a : Bool, ∀ b : Bool, a = b) :=
  fun ⟨_, h⟩ => Bool.noConfusion ((h false).symm.trans (h true))
-- END: ch07-order

end LeanBook.Ch07
