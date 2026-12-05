import LeanBook.Ch11

namespace LeanBook.Ch12

-- BEGIN: ch12-unbundled
structure GroupStr (G : Type) where
  mul : G → G → G
  one : G
  inv : G → G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  inv_mul : ∀ a, mul (inv a) a = one

def intGS : GroupStr Int where
  mul := Int.add
  one := 0
  inv := Int.neg
  mul_assoc := Int.add_assoc
  one_mul := Int.zero_add
  inv_mul := Int.add_left_neg

inductive Color where
  | red | blue

structure ColoredPoint extends Ch11.Point where
  color : Color

def mypoint : ColoredPoint where
  x := 1
  y := 2
  color := .red

#check mypoint.toPoint
theorem left_cancel {G : Type} (GS : GroupStr G) (a b c : G) (h : GS.mul a b = GS.mul a c) :
    b = c :=
  let H : Ch11.Bundled.Group := ⟨G, GS.mul, GS.one, GS.inv, GS.mul_assoc, GS.one_mul, GS.inv_mul⟩
  Ch11.Bundled.left_cancel H a b c h
-- END: ch12-unbundled

-- BEGIN: ch12-printable
structure PrintableOps (α : Type) where
  print : α → String

def printWith {α : Type} (ops : PrintableOps α) (x : α) : String :=
  ops.print x

class Printable (α : Type) where
  print : α → String

instance printable_Nat : Printable Nat where
  print := toString

instance printable_Bool : Printable Bool where
  print := toString

instance printable_Prod {α β : Type} [pa : Printable α] [pb : Printable β] :
    Printable (α × β) where
  print p := "(" ++ pa.print p.1 ++ ", " ++ pb.print p.2 ++ ")"

#synth Printable (Nat × Bool)
#eval Printable.print (3, true)
#eval Printable.print ((1, 2), (true, (1, false)))
#check @printWith
#check @Printable.print

/-- error: failed to synthesize -/
#guard_msgs (error, substring := true) in
#synth Printable (List Nat)
-- END: ch12-printable

-- BEGIN: ch12-monoid
class Monoid (α : Type) where
  mul : α → α → α
  one : α
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a

instance natAddMonoid : Monoid Nat where
  mul := Nat.add
  one := 0
  mul_assoc := Nat.add_assoc
  one_mul := Nat.zero_add
  mul_one := Nat.add_zero

instance prodMonoid {α β : Type} [mα : Monoid α] [mβ : Monoid β] :
    Monoid (α × β) where
  mul a b := (mα.mul a.1 b.1, mβ.mul a.2 b.2)
  one := (mα.one, mβ.one)
  mul_assoc a b c :=
    Prod.ext (mα.mul_assoc a.1 b.1 c.1) (mβ.mul_assoc a.2 b.2 c.2)
  one_mul a := Prod.ext (mα.one_mul a.1) (mβ.one_mul a.2)
  mul_one a := Prod.ext (mα.mul_one a.1) (mβ.mul_one a.2)

#synth Monoid (Nat × Nat)
#eval Monoid.mul ((1, 2) : Nat × Nat) (3, 4)
-- END: ch12-monoid

-- BEGIN: ch12-monoid-choice
@[instance_reducible]
def natMulMonoid : Monoid Nat where
  mul := Nat.mul
  one := 1
  mul_assoc := Nat.mul_assoc
  one_mul := Nat.one_mul
  mul_one := Nat.mul_one

local infixl:70 " *** " => Monoid.mul

#eval 2 *** 3
#eval @Monoid.mul Nat natMulMonoid 2 3
-- END: ch12-monoid-choice

end LeanBook.Ch12
