namespace LeanBook.Ch09

-- BEGIN: ch09-recursion
inductive N where
  | zero : N
  | succ : N → N

def add (n : N) : N → N
  | .zero => n
  | .succ m => .succ (add n m)

noncomputable def add' (n m : N) : N :=
  N.rec n (fun _ result => N.succ result) m

#check @N.rec
-- END: ch09-recursion

-- BEGIN: ch09-one-add
theorem one_add : ∀ m : N, add (.succ .zero) m = .succ m
  | .zero => rfl
  | .succ m => congrArg N.succ (one_add m)
-- END: ch09-one-add

-- BEGIN: ch09-lists
inductive L (α : Type) where
  | nil : L α
  | cons : α → L α → L α

def length {α : Type} : L α → Nat
  | .nil => 0
  | .cons _ xs => length xs + 1

def append {α : Type} : L α → L α → L α
  | .nil, ys => ys
  | .cons x xs, ys => .cons x (append xs ys)

theorem length_append {α : Type} (xs ys : L α) :
    length (append xs ys) = length ys + length xs :=
  match xs with
  | .nil => rfl
  | .cons _ tail => congrArg (fun n => n + 1) (length_append tail ys)
-- END: ch09-lists

-- BEGIN: ch09-binders
def length_fixed : {α : Type} → L α → Nat
  | _, .nil => 0
  | _, .cons _ xs => length_fixed xs + 1

#reduce (fun n : Nat => n + 0)
#reduce (fun n : Nat => 0 + n)

example (f : Nat → Nat) : (fun x => f x) = f := rfl
example (p : Nat × Nat) : (p.1, p.2) = p := rfl
-- END: ch09-binders

-- BEGIN: ch09-notation
local notation "⟦⟧" => L.nil
local infixr:67 " ::: " => L.cons

#check (1 ::: 2 ::: ⟦⟧ : L Nat)

def modEq (a b n : Nat) : Prop := a % n = b % n
local notation:50 a " ≡ " b " (mod " n ")" => modEq a b n

example : 1 ≡ 5 (mod 4) := rfl
-- END: ch09-notation

end LeanBook.Ch09
