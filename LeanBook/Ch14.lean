import LeanBook.Ch10
import Mathlib.Tactic.Use

namespace LeanBook.Ch14

-- BEGIN: ch14-witness
example : ∃ n : Nat, n + n = 6 := by
  exact ⟨3, rfl⟩

example : ∃ n : Nat, n + n = 6 := by
  use 3

example {α : Type} {P : α → Prop} (h : ∃ x, P x) :
    ∃ x, P x ∧ True := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, hx, True.intro⟩
-- END: ch14-witness

-- BEGIN: ch14-hypothesis
example (a b c : Nat) : a + (b + c) = a + (c + b) := by
  rw [Nat.add_comm b c]

example (a b : Nat) (h : 0 + a = b) : a = b := by
  rw [Nat.zero_add] at h
  exact h

example (f : Nat → Nat) (a b c : Nat) (h : f (a + (b + c)) = 10) :
    f (a + (c + b)) = 10 := by
  rw [Nat.add_comm b c] at h
  exact h

example (p q : Prop) (hp : p) (hnp : ¬ p) : q := by
  contradiction
-- END: ch14-hypothesis

-- BEGIN: ch14-boolean-only
namespace Attempt1

class DecidableX (p : Prop) where
  decideX : Bool

def is_even : Nat → Bool
  | 0 => true
  | 1 => false
  | n + 2 => is_even n

def is_evil (n : Nat) : Bool := !is_even n

instance (n : Nat) : DecidableX (Ch10.Even n) := ⟨is_evil n⟩

example : Ch10.Even 0 := .base
#eval @DecidableX.decideX (Ch10.Even 0) inferInstance

end Attempt1
-- END: ch14-boolean-only

-- BEGIN: ch14-decider
def is_even : (n : Nat) → Decidable (Ch10.Even n)
  | 0 => .isTrue .base
  | 1 => .isFalse Ch10.one_not_even
  | n + 2 =>
      match is_even n with
      | .isTrue h => .isTrue (.step h)
      | .isFalse hn => .isFalse (fun h => hn (Ch10.n_minus_two_even h))

instance even_is_decidable (n : Nat) : Decidable (Ch10.Even n) := is_even n

#synth Decidable (Ch10.Even 3)
#reduce decide (Ch10.Even 3)

example : Ch10.Even 18 := by decide
example : ¬ Ch10.Even 11 := by decide
-- END: ch14-decider

end LeanBook.Ch14
