import LeanBook.Ch10
import LeanBook.Ch11

namespace Solutions.Ch11

open LeanBook.Ch11

-- BEGIN: ch11-old-1-solution
def verticalPoint : Point := { y := 5 }

example : sumFields verticalPoint = 5 := rfl
#eval sumFields verticalPoint
-- END: ch11-old-1-solution

-- BEGIN: ch11-old-2-solution
theorem liftY_y (p : Point) : (liftY p).y = p.y + 1 := rfl
-- END: ch11-old-2-solution

namespace CompactSizedList
-- BEGIN: ch11-compact-sized-list-maps
open LeanBook.Ch10 (Vec)

abbrev SizedList (X : Type) (n : Nat) :=
  { xs : List X // xs.length = n }

def toSizedList {X : Type} : {n : Nat} → Vec X n → SizedList X n
  | _, .nil => ⟨[], rfl⟩
  | _, .cons x v =>
      let tail := toSizedList v
      ⟨x :: tail.val, congrArg Nat.succ tail.property⟩

def vecOfLength {X : Type} :
    (xs : List X) → (n : Nat) → xs.length = n → Vec X n
  | [], 0, _ => .nil
  | [], _ + 1, h => nomatch h
  | _ :: _, 0, h => nomatch h
  | x :: xs, n + 1, h => .cons x (vecOfLength xs n (Nat.succ.inj h))

def toVec {X : Type} {n : Nat} (xs : SizedList X n) : Vec X n :=
  vecOfLength xs.val n xs.property
-- END: ch11-compact-sized-list-maps

-- BEGIN: ch11-compact-sized-list-inverses
theorem toVec_toSizedList {X : Type} :
    {n : Nat} → (v : Vec X n) → toVec (toSizedList v) = v
  | _, .nil => rfl
  | _, .cons x v => congrArg (Vec.cons x) (toVec_toSizedList v)

private theorem list_roundtrip {X : Type} :
    (xs : List X) → (n : Nat) → (h : xs.length = n) →
      (toSizedList (vecOfLength xs n h)).val = xs
  | [], 0, _ => rfl
  | [], _ + 1, h => nomatch h
  | _ :: _, 0, h => nomatch h
  | x :: xs, n + 1, h =>
      congrArg (List.cons x) (list_roundtrip xs n (Nat.succ.inj h))

theorem toSizedList_toVec {X : Type} {n : Nat} (xs : SizedList X n) :
    toSizedList (toVec xs) = xs :=
  Subtype.ext (list_roundtrip xs.val n xs.property)
-- END: ch11-compact-sized-list-inverses
end CompactSizedList

-- BEGIN: ch11-old-3-solution
def trivialGroup : Bundled.Group where
  carrier := Unit
  mul := fun _ _ => ()
  one := ()
  inv := fun _ => ()
  mul_assoc := fun _ _ _ => rfl
  one_mul := fun a => match a with | () => rfl
  inv_mul := fun _ => rfl
-- END: ch11-old-3-solution

-- BEGIN: ch11-old-4-solution
-- Homework 5, câu 1.4–1.8.
section

local infixr:35 (priority := high) " ∧ " => LeanBook.Ch10.Logic.And

example {q : Prop} (h : LeanBook.Ch11.Logic.False) : q := nomatch h

example : LeanBook.Ch11.Logic.Exists (fun n : Nat => n + n = 4) := .intro 2 rfl

example {A : Type} {P : A → Prop} {q : Prop} (h : LeanBook.Ch11.Logic.Exists P)
    (k : ∀ x, P x → q) : q :=
  match h with
  | .intro x hx => k x hx

theorem exists_and {A : Type} {P Q : A → Prop}
    (h : LeanBook.Ch11.Logic.Exists (fun x => P x ∧ Q x)) :
    LeanBook.Ch11.Logic.Exists P ∧ LeanBook.Ch11.Logic.Exists Q :=
  match h with
  | .intro x ⟨hp, hq⟩ => ⟨.intro x hp, .intro x hq⟩

theorem exists_and_exists :
    LeanBook.Ch11.Logic.Exists (fun x : Bool => x = true) ∧
      LeanBook.Ch11.Logic.Exists (fun x : Bool => x = false) :=
  ⟨.intro true rfl, .intro false rfl⟩

theorem not_exists_and :
    ¬ LeanBook.Ch11.Logic.Exists (fun x : Bool => x = true ∧ x = false) :=
  fun h =>
    match h with
    | .intro _ ⟨ht, hf⟩ => Bool.noConfusion (ht.symm.trans hf)

end
-- END: ch11-old-4-solution

-- BEGIN: ch11-old-5-solution
-- Homework 5, câu 5.1–5.6. Mỗi cấu trúc dùng đối số tường minh.
namespace Monoid

structure Monoid (A : Type) where
  mul : A → A → A
  one : A
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a

def additionMonoid : Monoid Nat where
  mul := Nat.add
  one := 0
  mul_assoc := Nat.add_assoc
  one_mul := Nat.zero_add
  mul_one := Nat.add_zero

def listMonoid (A : Type) : Monoid (List A) where
  mul := List.append
  one := []
  mul_assoc := List.append_assoc
  one_mul := List.nil_append
  mul_one := List.append_nil

def productMonoid {A B : Type} (M : Monoid A) (N : Monoid B) : Monoid (A × B) where
  mul a b := (M.mul a.1 b.1, N.mul a.2 b.2)
  one := (M.one, N.one)
  mul_assoc a b c := Prod.ext (M.mul_assoc a.1 b.1 c.1) (N.mul_assoc a.2 b.2 c.2)
  one_mul a := Prod.ext (M.one_mul a.1) (N.one_mul a.2)
  mul_one a := Prod.ext (M.mul_one a.1) (N.mul_one a.2)

def countAndList : Monoid (Nat × List Bool) := productMonoid additionMonoid (listMonoid Bool)

example : countAndList.mul (2, [true]) (3, [false, true]) = (5, [true, false, true]) := rfl

def opposite {A : Type} (M : Monoid A) : Monoid A where
  mul a b := M.mul b a
  one := M.one
  mul_assoc a b c := (M.mul_assoc c b a).symm
  one_mul := M.mul_one
  mul_one := M.one_mul

theorem opposite_opposite {A : Type} (M : Monoid A) : opposite (opposite M) = M := rfl

def functionMonoid (A : Type) : Monoid (A → A) where
  mul := Function.comp
  one := id
  mul_assoc := fun _ _ _ => rfl
  one_mul := fun _ => rfl
  mul_one := fun _ => rfl

theorem one_unique {A : Type} (M : Monoid A) (e : A) (h : ∀ a, M.mul e a = a) :
    e = M.one :=
  (M.mul_one e).symm.trans (h M.one)

end Monoid
-- END: ch11-old-5-solution

-- BEGIN: ch11-old-5-bundled-group
-- Homework 5, câu 6.1 ở đầu tệp. Các kết quả 6.2–6.3 nằm ở chương.
example (G : Bundled.Group) (a b c : G.carrier) :
    G.mul a b = G.mul a c → b = c := Bundled.left_cancel G a b c
example (G : Bundled.Group) (a : G.carrier) : G.mul a (G.inv a) = G.one :=
  Bundled.mul_inv G a
example (G : Bundled.Group) (a : G.carrier) : G.mul a G.one = a :=
  Bundled.mul_one G a
-- END: ch11-old-5-bundled-group

-- BEGIN: ch11-old-5-hierarchy
-- Homework 6, câu 1–5. Dùng hệ cấu trúc đóng gói của chương.
namespace Semigroup

open LeanBook.Ch11.Semigroup

theorem monoid_is_monoid (M : Monoid) : IsMonoid M.toSemigroup :=
  ⟨M.one, M.one_mul, M.mul_one⟩

structure Ab extends Group where
  mul_comm : ∀ a b, mul a b = mul b a

theorem one_unique (M : Monoid) (e : M) (hleft : ∀ a, M.mul e a = a)
    (_hright : ∀ a, M.mul a e = a) : e = M.one :=
  (M.mul_one e).symm.trans (hleft M.one)

namespace Group

theorem left_cancel (G : Group) (a b c : G) (h : G.mul a b = G.mul a c) : b = c :=
  let H : Bundled.Group := ⟨G.carrier, G.mul, G.one, G.inv, G.mul_assoc, G.one_mul, G.inv_mul⟩
  Bundled.left_cancel H a b c h

theorem right_cancel (G : Group) (a b c : G) (h : G.mul b a = G.mul c a) : b = c :=
  calc
    b = G.mul b G.one := (G.mul_one b).symm
    _ = G.mul b (G.mul a (G.inv a)) := congrArg (G.mul b) (G.mul_inv a).symm
    _ = G.mul (G.mul b a) (G.inv a) := (G.mul_assoc b a (G.inv a)).symm
    _ = G.mul (G.mul c a) (G.inv a) := congrArg (fun t => G.mul t (G.inv a)) h
    _ = G.mul c (G.mul a (G.inv a)) := G.mul_assoc c a (G.inv a)
    _ = G.mul c G.one := congrArg (G.mul c) (G.mul_inv a)
    _ = c := G.mul_one c

theorem idemp_eq_one (G : Group) (c : G) (h : G.mul c c = c) : c = G.one :=
  left_cancel G c c G.one (h.trans (G.mul_one c).symm)

end Group
end Semigroup
-- END: ch11-old-5-hierarchy

-- BEGIN: ch11-old-6-solution
-- Homework 7, câu 24.1–24.2.
def unitSquare : Rect := {}
def wide : Rect := { width := 5 }
def tall : Rect := { wide with height := 7 }

def Rect.area : Rect → Nat
  | { width := w, height := h } => w * h

example : Rect.area tall = 35 := rfl
#eval tall
-- END: ch11-old-6-solution

namespace CompactStructures

-- BEGIN: sol-compact-monoid-projection
open LeanBook.Ch11.Semigroup (Monoid Semigroup)

def customMonoidToSemigroup (M : Monoid) : Semigroup where
  carrier := M.carrier
  nonempty := M.nonempty
  mul := M.mul
  mul_assoc := M.mul_assoc

theorem customMonoidToSemigroup_eq :
    customMonoidToSemigroup = Monoid.toSemigroup := rfl
-- END: sol-compact-monoid-projection

end CompactStructures

end Solutions.Ch11
