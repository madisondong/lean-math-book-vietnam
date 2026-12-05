namespace LeanBook.Ch10

-- BEGIN: ch10-parameters-indices
inductive Vec (α : Type) : Nat → Type where
  | nil : Vec α 0
  | cons {n : Nat} : α → Vec α n → Vec α (n + 1)

def Vec.head {α : Type} {n : Nat} : Vec α (n + 1) → α
  | .cons x _ => x

inductive Even : Nat → Prop where
  | base : Even 0
  | step {n : Nat} : Even n → Even (n + 2)

theorem n_minus_two_even {n : Nat} : Even (n + 2) → Even n
  | .step h => h

theorem one_not_even : ¬ Even 1 := fun h => nomatch h
-- END: ch10-parameters-indices

-- BEGIN: ch10-even-witness
theorem even_is_2k {n : Nat} (h : Even n) : ∃ k : Nat, n = 2 * k :=
  match h with
  | .base => ⟨0, rfl⟩
  | .step h' =>
      match even_is_2k h' with
      | ⟨k, hk⟩ => ⟨k + 1, congrArg (fun n => n + 2) hk⟩

theorem mul_two_even : ∀ k : Nat, Even (2 * k)
  | 0 => .base
  | k + 1 => .step (mul_two_even k)

theorem k2_is_even {n : Nat} : (∃ k : Nat, n = 2 * k) → Even n
  | ⟨k, hk⟩ => hk.symm ▸ mul_two_even k
-- END: ch10-even-witness

-- BEGIN: ch10-logic-types
namespace Logic

inductive Prod (A B : Type) : Type where
  | pair : A → B → Prod A B

def Prod.left {A B : Type} : Prod A B → A
  | .pair a _ => a

def Prod.right {A B : Type} : Prod A B → B
  | .pair _ b => b

inductive And (p q : Prop) : Prop where
  | intro : p → q → And p q

theorem And.left {p q : Prop} : And p q → p
  | .intro hp _ => hp

theorem And.right {p q : Prop} : And p q → q
  | .intro _ hq => hq

inductive Or (p q : Prop) : Prop where
  | inl : p → Or p q
  | inr : q → Or p q

theorem Or.elim {p q r : Prop} :
    Or p q → (p → r) → (q → r) → r
  | .inl hp, left, _ => left hp
  | .inr hq, _, right => right hq

end Logic
-- END: ch10-logic-types

-- BEGIN: ch10-collatz
def is_odd (n : Nat) : Prop := ∃ k : Nat, 2 * k + 1 = n

inductive Collatz : Nat → Prop where
  | base : Collatz 1
  | even (n : Nat) : Collatz n → Collatz (2 * n)
  | odd (n : Nat) : is_odd n → Collatz (3 * n + 1) → Collatz n

example : Collatz 4 := .even 2 (.even 1 .base)

def CollatzConjecture : Prop := ∀ n : Nat, 0 < n → Collatz n
-- END: ch10-collatz

-- BEGIN: ch10-type-index
namespace Domenic

inductive WeirdTree : Type → Type 1 where
  | leaf {A : Type} : A → WeirdTree A
  | branch {A : Type} : WeirdTree (A × A) → WeirdTree A

example : WeirdTree Nat := .branch (.branch (.leaf ((1, 2), (3, 4))))

inductive Collatz (k : Nat) : Nat → Prop where
  | base : Collatz k k
  | even (n : Nat) : Collatz k n → Collatz k (2 * n)
  | odd (n : Nat) : is_odd n → Collatz k (3 * n + 1) → Collatz k n

inductive SetThing : Type 1 where
  | thing : Type → SetThing

end Domenic
-- END: ch10-type-index

end LeanBook.Ch10
