/-! Chương 8. Đẳng thức và bước đầu với kiểu quy nạp. -/

namespace LeanBook.Ch08

-- BEGIN: ch08-types
#check @Eq
#check Eq 2 3
#check true = True

/-- error: failed to synthesize instance of type class -/
#guard_msgs (error, drop info, substring := true) in
#check true = 2
-- END: ch08-types

-- BEGIN: ch08-reflexivity
example : 2 + 2 = 3 + 1 := Eq.refl 4

def f : Nat → Nat := fun x => x * x
example : f 3 = 9 := rfl

example (n : Nat) : n + 0 = n := rfl
example (n : Nat) : 0 + n = n := Nat.zero_add n
-- END: ch08-reflexivity

-- BEGIN: ch08-rfl-failure
/-- error: Type mismatch -/
#guard_msgs (substring := true) in
example (n : Nat) : 0 + n = n := rfl
-- END: ch08-rfl-failure

-- BEGIN: ch08-substitution
theorem my_symm {A : Type} {a b : A} (h : a = b) : b = a :=
  Eq.subst (motive := fun x => x = a) h (Eq.refl a)

theorem congruence {A B : Type} (f : A → B) {a b : A} (h : a = b) :
    f a = f b :=
  Eq.subst (motive := fun x => f a = f x) h (Eq.refl (f a))

example {A : Type} {P : A → Prop} {a b : A} (h : a = b) (ha : P a) :
    P b := h ▸ ha

example (a b : Nat) (h : a = b) : b + 1 = a + 1 := h ▸ rfl
-- END: ch08-substitution

-- BEGIN: ch08-calc
example (a b c : Nat) : (a + b) * c = c * a + c * b :=
  calc
    (a + b) * c = c * (a + b) := Nat.mul_comm (a + b) c
    _ = c * a + c * b := Nat.mul_add c a b

example {a b c : Nat} (hab : a = b) (hbc : b = c) : c = a :=
  (Eq.trans hab hbc).symm
-- END: ch08-calc

-- BEGIN: ch08-inductive
namespace MyNat

inductive N : Type where
  | zero
  | succ : N → N

open N

def isZero : N → Bool
  | zero => true
  | succ _ => false

def pred : N → N
  | zero => zero
  | succ n => n

def add (n : N) : N → N
  | zero => n
  | succ m => succ (add n m)

example : pred (succ zero) = zero := rfl
example : isZero (succ zero) = false := rfl
example (n : N) : add n (succ zero) = succ n := rfl
end MyNat
-- END: ch08-inductive

end LeanBook.Ch08
