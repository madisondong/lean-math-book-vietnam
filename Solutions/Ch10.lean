import LeanBook.Ch10

namespace Solutions.Ch10

open LeanBook.Ch10

inductive Odd : Nat → Prop where
  | base : Odd 1
  | step {n : Nat} : Odd n → Odd (n + 2)

example : Even 6 ∧ ¬ Even 3 :=
  ⟨.step (.step (.step .base)), fun h => one_not_even (n_minus_two_even h)⟩

example : Collatz 5 :=
  .odd 5 ⟨2, rfl⟩ (.even 8 (.even 4 (.even 2 (.even 1 .base))))

end Solutions.Ch10
