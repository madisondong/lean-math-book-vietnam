import LeanBook.Ch11

namespace Solutions.Ch11

open LeanBook.Ch11

def verticalPoint : Point := { y := 5 }

example : sumFields verticalPoint = 5 := rfl

theorem liftY_y (p : Point) : (liftY p).y = p.y + 1 := rfl

def trivialGroup : Bundled.Group where
  carrier := Unit
  mul := fun _ _ => ()
  one := ()
  inv := fun _ => ()
  mul_assoc := fun _ _ _ => rfl
  one_mul := fun a => match a with | () => rfl
  inv_mul := fun _ => rfl

end Solutions.Ch11
