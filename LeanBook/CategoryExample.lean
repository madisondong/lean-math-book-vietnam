import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.Types.Basic

set_option autoImplicit false

namespace LeanBook.CategoryExample

open CategoryTheory

-- BEGIN: project-functor-composition
universe u

example {X Y Z : Type u} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g) x = g (f x) := rfl

example {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    F.map (f ≫ g) = F.map f ≫ F.map g :=
  F.map_comp f g
-- END: project-functor-composition

end LeanBook.CategoryExample
