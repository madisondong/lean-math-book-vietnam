import LeanBook.Ch10

namespace Solutions.Ch10

open LeanBook.Ch10

-- BEGIN: ch10-old-1-solution
inductive Odd : Nat → Prop where
  | base : Odd 1
  | step {n : Nat} : Odd n → Odd (n + 2)
-- END: ch10-old-1-solution

-- BEGIN: ch10-old-2-solution
example : Even 6 ∧ ¬ Even 3 :=
  ⟨.step (.step (.step .base)), fun h => one_not_even (n_minus_two_even h)⟩
-- END: ch10-old-2-solution

-- BEGIN: ch10-old-3-solution
example : Collatz 5 :=
  .odd 5 ⟨2, rfl⟩ (.even 8 (.even 4 (.even 2 (.even 1 .base))))
-- END: ch10-old-3-solution

-- BEGIN: ch10-old-4-solution
-- Homework 5, câu 1.1–1.3.
example {p q : Prop} : Logic.And p q → p
  | .intro hp _ => hp

example {p q : Prop} : Logic.And p q → q
  | .intro _ hq => hq

example {p q r : Prop} : Logic.Or p q → (p → r) → (q → r) → r
  | .inl hp, left, _ => left hp
  | .inr hq, _, right => right hq
-- END: ch10-old-4-solution

-- BEGIN: ch10-old-4-odd
-- Homework 5, câu 2.1–2.5.
theorem nine_odd : Odd 9 := .step (.step (.step (.step .base)))

theorem remove_two {n : Nat} : Odd (n + 2) → Odd n
  | .step h => h

theorem four_not_odd (h : Odd 4) : False := nomatch (remove_two (remove_two h))

theorem add_four {n : Nat} (h : Odd n) : Odd (n + 4) := .step (.step h)

theorem odd_sub_two_false : ¬ (∀ n, Odd n → Odd (n - 2)) :=
  fun h => nomatch (h 1 .base)
-- END: ch10-old-4-odd

-- BEGIN: ch10-old-4-parity
-- Homework 5, câu 3.1–3.8.
theorem even_to_odd {n : Nat} (h : Even n) : Odd (n + 1) :=
  match h with
  | .base => .base
  | .step h' => .step (even_to_odd h')

theorem odd_to_even {n : Nat} (h : Odd n) : Even (n + 1) :=
  match h with
  | .base => .step .base
  | .step h' => .step (odd_to_even h')

theorem odd_add_odd {n m : Nat} (hn : Odd n) (hm : Odd m) : Even (n + m) :=
  match hm with
  | .base => odd_to_even hn
  | .step hm' => .step (odd_add_odd hn hm')

theorem odd_as_double {n : Nat} (h : Odd n) : ∃ k : Nat, n = 2 * k + 1 :=
  match h with
  | .base => ⟨0, rfl⟩
  | .step h' =>
    match odd_as_double h' with
    | ⟨k, hk⟩ => ⟨k + 1, congrArg (fun t => t + 2) hk⟩

theorem odd_iff_double (n : Nat) : Odd n ↔ ∃ k : Nat, n = 2 * k + 1 :=
  ⟨odd_as_double, fun ⟨k, hk⟩ => hk.symm ▸ even_to_odd (mul_two_even k)⟩

inductive Udd : Nat → Prop where
  | intro {n : Nat} : Even n → Udd (n + 1)

theorem odd_udd (n : Nat) : Odd n ↔ Udd n :=
  ⟨fun h =>
    match odd_as_double h with
    | ⟨k, hk⟩ => hk.symm ▸ Udd.intro (mul_two_even k),
    fun h =>
      match h with
      | .intro h' => even_to_odd h'⟩
-- END: ch10-old-4-parity

-- BEGIN: ch10-old-4-exhaustive
theorem even_or_odd : ∀ n : Nat, Even n ∨ Odd n
  | 0 => Or.inl .base
  | n + 1 =>
    (even_or_odd n).elim
      (fun he => Or.inr (even_to_odd he))
      (fun ho => Or.inl (odd_to_even ho))

theorem even_disjoint_odd {n : Nat} (he : Even n) : ¬ Odd n :=
  match he with
  | .base => fun ho => nomatch ho
  | .step he' => fun ho => even_disjoint_odd he' (remove_two ho)

theorem not_even_and_odd (n : Nat) : ¬ (Even n ∧ Odd n) :=
  fun ⟨he, ho⟩ => even_disjoint_odd he ho

example (n : Nat) : Even n ↔ ∃ k : Nat, n = 2 * k :=
  ⟨even_is_2k, k2_is_even⟩
-- END: ch10-old-4-exhaustive

-- BEGIN: ch10-old-5-solution
-- Homework 5, câu 4.1–4.3.
inductive LabeledChain (n : Nat) : Type where
  | base : LabeledChain n
  | step : LabeledChain n → LabeledChain n

inductive CountedChain : Nat → Type where
  | base : CountedChain 0
  | step {n : Nat} : CountedChain n → CountedChain (n + 1)

def labeledTwo : LabeledChain 2 := .step (.step .base)
def countedTwo : CountedChain 2 := .step (.step .base)
def labeledThree : LabeledChain 2 := .step (.step (.step .base))
-- Ba lần step từ base cho CountedChain 3, kiểu đích khác CountedChain 2.
-- END: ch10-old-5-solution

-- BEGIN: ch10-old-5-vectors
namespace VectorSolution
inductive Vec (A : Type) : Nat → Type where
  | nil : Vec A 0
  | cons {n : Nat} : A → Vec A n → Vec A (n + 1)

example : Vec Bool 2 := .cons true (.cons false .nil)

def Vec.head {A : Type} {n : Nat} : Vec A (n + 1) → A
  | .cons a _ => a

def Vec.toList {A : Type} {n : Nat} : Vec A n → List A
  | .nil => []
  | .cons a v => a :: v.toList

theorem Vec.length_toList {A : Type} {n : Nat} (v : Vec A n) :
    v.toList.length = n :=
  match v with
  | .nil => rfl
  | .cons _ tail => congrArg Nat.succ tail.length_toList
end VectorSolution
-- END: ch10-old-5-vectors

-- BEGIN: ch10-old-5-relations
-- Homework 5, câu 4.4–4.7.
inductive Le (n : Nat) : Nat → Prop where
  | refl : Le n n
  | step {m : Nat} : Le n m → Le n (m + 1)

inductive Le' : Nat → Nat → Prop where
  | zero {m : Nat} : Le' 0 m
  | succ {n m : Nat} : Le' n m → Le' (n + 1) (m + 1)

inductive Reach {A : Type} (R : A → A → Prop) (a : A) : A → Prop where
  | refl : Reach R a a
  | step {b c : A} : Reach R a b → R b c → Reach R a c

example : Le 2 4 := .step (.step .refl)
example : Le' 2 4 := .succ (.succ .zero)
example : Reach (fun m n : Nat => n = m + 1) 0 3 :=
  .step (.step (.step .refl rfl) rfl) rfl
-- END: ch10-old-5-relations

-- BEGIN: ch10-old-5-equivalence
theorem le'_refl : ∀ n, Le' n n
  | 0 => .zero
  | n + 1 => .succ (le'_refl n)

theorem le'_step {n m : Nat} (h : Le' n m) : Le' n (m + 1) :=
  match h with
  | .zero => .zero
  | .succ h' => .succ (le'_step h')

theorem le_zero_left : ∀ m, Le 0 m
  | 0 => .refl
  | m + 1 => .step (le_zero_left m)

theorem le_succ_both {n m : Nat} (h : Le n m) : Le (n + 1) (m + 1) :=
  match h with
  | .refl => .refl
  | .step h' => .step (le_succ_both h')

theorem Le.toLe' {n m : Nat} (h : Le n m) : Le' n m :=
  match h with
  | .refl => le'_refl n
  | .step h' => le'_step h'.toLe'

theorem Le'.toLe {n m : Nat} (h : Le' n m) : Le n m :=
  match h with
  | .zero => le_zero_left _
  | .succ h' => le_succ_both h'.toLe

theorem le_iff_le' (n m : Nat) : Le n m ↔ Le' n m :=
  ⟨Le.toLe', Le'.toLe⟩
-- END: ch10-old-5-equivalence

end Solutions.Ch10
