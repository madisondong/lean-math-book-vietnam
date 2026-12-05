import LeanBook.Ch12
import Solutions.Ch11

namespace Solutions.Ch12

open LeanBook.Ch11 (Rect)
open Solutions.Ch11 (unitSquare wide tall)

-- BEGIN: ch12-old-1-solution
class HasArea (α : Type) where
  area : α → Nat

instance rectHasArea : HasArea Rect where
  area := Solutions.Ch11.Rect.area

instance prodHasArea {α β : Type} [a : HasArea α] [b : HasArea β] :
    HasArea (α × β) where
  area p := a.area p.1 + b.area p.2

instance listHasArea {α : Type} [a : HasArea α] : HasArea (List α) where
  area := List.foldr (fun x total => a.area x + total) 0

open HasArea

example : area (wide, [tall, unitSquare]) = 41 := rfl
-- END: ch12-old-1-solution
-- BEGIN: ch12-old-2-solution
#synth HasArea (Rect × List Rect)

/-- error: failed to synthesize instance of type class -/
#guard_msgs (error, substring := true) in
#eval area (wide, "hello")

-- Thể hiện cho tích cần HasArea Rect và HasArea String.
-- Chỉ HasArea Rect đã có ở đây.
-- END: ch12-old-2-solution

-- BEGIN: ch12-old-5-solution
instance listMonoid (α : Type) : LeanBook.Ch12.Monoid (List α) where
  mul := List.append
  one := []
  mul_assoc := List.append_assoc
  one_mul := List.nil_append
  mul_one := List.append_nil
-- END: ch12-old-5-solution

-- BEGIN: ch12-old-3-solution
-- Homework 6, câu 13–16.
namespace Semigroup

open LeanBook.Ch11.Semigroup

def MyNat : Monoid where
  carrier := Nat
  nonempty := ⟨0⟩
  mul := Nat.add
  mul_assoc := Nat.add_assoc
  one := 0
  one_mul := Nat.zero_add
  mul_one := Nat.add_zero

theorem mynat_is_not_group : ¬ IsGroup MyNat.toSemigroup :=
  fun ⟨e, he, _, inv⟩ =>
    let he0 : (show Nat from e) = (0 : Nat) := he (0 : Nat)
    match inv (1 : Nat) with
    | ⟨b, hb, _⟩ =>
      let nb : Nat := b
      let h : nb + 1 = 0 := hb.trans he0
      Nat.succ_ne_zero nb h
-- END: ch12-old-3-solution

-- BEGIN: ch12-old-3-positive
inductive Pos : Nat → Prop where
  | base : Pos 1
  | step {n : Nat} : Pos n → Pos (n + 1)

structure PosNat where
  val : Nat
  positive : Pos val

theorem pos_succ : ∀ n : Nat, Pos (n + 1)
  | 0 => .base
  | n + 1 => .step (pos_succ n)

theorem pos_add_left (n : Nat) {m : Nat} (hm : Pos m) : Pos (n + m) :=
  match hm with
  | .base => pos_succ n
  | .step h => .step (pos_add_left n h)

theorem PosNat.ext {a b : PosNat} (h : a.val = b.val) : a = b :=
  match a, b, h with
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

def posNatAdd (a b : PosNat) : PosNat := ⟨a.val + b.val, pos_add_left a.val b.positive⟩

def MyPosNat : Semigroup where
  carrier := PosNat
  nonempty := ⟨⟨1, .base⟩⟩
  mul := posNatAdd
  mul_assoc a b c := PosNat.ext (Nat.add_assoc a.val b.val c.val)

theorem pos_ne_zero {n : Nat} (h : Pos n) : n ≠ 0 :=
  match h with
  | .base => Nat.succ_ne_zero 0
  | .step _ => Nat.succ_ne_zero _

theorem myposnat_is_not_monoid : ¬ IsMonoid MyPosNat :=
  fun ⟨e, he, _⟩ =>
    let h : e.val + 1 = 0 + 1 := congrArg PosNat.val (he ⟨1, .base⟩)
    pos_ne_zero e.positive (Nat.add_right_cancel h)
-- END: ch12-old-3-positive

-- BEGIN: ch12-old-3-integers
def MyInt : Group where
  carrier := Int
  nonempty := ⟨0⟩
  mul := Int.add
  mul_assoc := Int.add_assoc
  one := 0
  one_mul := Int.zero_add
  mul_one := Int.add_zero
  inv := Int.neg
  inv_mul := Int.add_left_neg
  mul_inv := Int.add_right_neg

theorem myint_is_abelian : IsAbelian MyInt.toSemigroup := Int.add_comm

end Semigroup
-- END: ch12-old-3-integers

-- BEGIN: ch12-old-4-solution
-- Homework 6, câu 17. Các hoán vị của ba phần tử.
namespace Nonabelian

open LeanBook.Ch11.Semigroup

structure Permutation where
  forward : Fin 3 → Fin 3
  reverse : Fin 3 → Fin 3
  left : ∀ x, reverse (forward x) = x
  right : ∀ x, forward (reverse x) = x

theorem Permutation.ext {p q : Permutation}
    (hf : p.forward = q.forward) (hr : p.reverse = q.reverse) : p = q := by
  cases p
  cases q
  cases hf
  cases hr
  rfl

def identity : Permutation := ⟨id, id, fun _ => rfl, fun _ => rfl⟩

def compose (p q : Permutation) : Permutation where
  forward x := p.forward (q.forward x)
  reverse x := q.reverse (p.reverse x)
  left x := (congrArg q.reverse (p.left (q.forward x))).trans (q.left x)
  right x := (congrArg p.forward (q.right (p.reverse x))).trans (p.right x)

def invert (p : Permutation) : Permutation := ⟨p.reverse, p.forward, p.right, p.left⟩

def MyGroup : Group where
  carrier := Permutation
  nonempty := ⟨identity⟩
  mul := compose
  one := identity
  inv := invert
  mul_assoc := fun _ _ _ => rfl
  one_mul := fun _ => rfl
  mul_one := fun _ => rfl
  inv_mul p := Permutation.ext (funext p.left) (funext p.left)
  mul_inv p := Permutation.ext (funext p.right) (funext p.right)

def switch (a b x : Fin 3) : Fin 3 :=
  if x = a then b else if x = b then a else x

def transposition (a b : Fin 3) (h : ∀ x, switch a b (switch a b x) = x) :
    Permutation := ⟨switch a b, switch a b, h, h⟩

theorem mygroup_is_not_abelian : ¬ IsAbelian MyGroup.toSemigroup :=
  fun h =>
    let p := transposition 0 1 (by decide)
    let q := transposition 1 2 (by decide)
    let h0 := congrArg (fun r : Permutation => r.forward 0) (h p q)
    (show (1 : Fin 3) ≠ 2 from by decide) h0

end Nonabelian
-- END: ch12-old-4-solution

-- BEGIN: ch12-old-4-finite
-- Homework 6, câu 18–19.
namespace Finiteness

open LeanBook.Ch11.Semigroup

def IsFinite (A : Type) : Prop := ∃ xs : List A, ∀ a : A, a ∈ xs

theorem bool_is_finite : IsFinite Bool :=
  ⟨[false, true], fun
    | false => List.Mem.head _
    | true => List.Mem.tail _ (List.Mem.head _)⟩

def boolGroup : Group where
  carrier := Bool
  nonempty := ⟨false⟩
  mul a b := a != b
  one := false
  inv := id
  mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  one_mul := fun a => by cases a <;> rfl
  mul_one := fun a => by cases a <;> rfl
  inv_mul := fun a => by cases a <;> rfl
  mul_inv := fun a => by cases a <;> rfl

theorem boolGroup_is_finite : IsFinite boolGroup.carrier := bool_is_finite

end Finiteness
-- END: ch12-old-4-finite

end Solutions.Ch12
