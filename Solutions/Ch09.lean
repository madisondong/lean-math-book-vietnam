import LeanBook.Ch09

namespace Solutions.Ch09

open LeanBook.Ch09

theorem zero_add : ∀ n : N, add N.zero n = n
  | .zero => rfl
  | .succ n => congrArg N.succ (zero_add n)

theorem length_append_in_order {α : Type} (xs ys : L α) :
    length (append xs ys) = length xs + length ys :=
  (length_append xs ys).trans (Nat.add_comm _ _)

def map {α β : Type} (f : α → β) : L α → L β
  | .nil => .nil
  | .cons x xs => .cons (f x) (map f xs)

theorem length_map {α β : Type} (f : α → β) : ∀ xs : L α,
    length (map f xs) = length xs
  | .nil => rfl
  | .cons _ xs => congrArg (fun n => n + 1) (length_map f xs)

end Solutions.Ch09
