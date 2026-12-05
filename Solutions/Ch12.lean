import LeanBook.Ch12

namespace Solutions.Ch12

structure Rect where
  width : Nat := 1
  height : Nat := 1

class HasArea (α : Type) where
  area : α → Nat

instance rectHasArea : HasArea Rect where
  area r := r.width * r.height

instance prodHasArea {α β : Type} [a : HasArea α] [b : HasArea β] :
    HasArea (α × β) where
  area p := a.area p.1 + b.area p.2

#synth HasArea (Rect × Rect)

example : HasArea.area (({ width := 5 }, {}) : Rect × Rect) = 6 := rfl

instance listMonoid (α : Type) : LeanBook.Ch12.Monoid (List α) where
  mul := List.append
  one := []
  mul_assoc := List.append_assoc
  one_mul := List.nil_append
  mul_one := List.append_nil

end Solutions.Ch12
