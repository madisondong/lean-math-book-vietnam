/-! Lời giải Chương 8. -/

namespace Solutions.Ch08

example (a b c : Nat) : a + b + c = a + (c + b) :=
  calc
    a + b + c = a + (b + c) := Nat.add_assoc a b c
    _ = a + (c + b) :=
      Eq.subst (motive := fun t => a + (b + c) = a + t) (Nat.add_comm b c) rfl

example {A : Type} {a b c : A} (hab : a = b) (hbc : b = c) : a = c :=
  Eq.subst (motive := fun x => a = x) hbc hab

inductive Heading where
  | north | east | south | west

def halfTurn : Heading → Heading
  | .north => .south
  | .east => .west
  | .south => .north
  | .west => .east

example : halfTurn (halfTurn Heading.east) = Heading.east := rfl

end Solutions.Ch08
