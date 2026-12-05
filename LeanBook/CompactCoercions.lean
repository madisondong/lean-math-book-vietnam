import LeanBook.Ch11

set_option autoImplicit false

namespace LeanBook.CompactCoercions

open LeanBook.Ch11.Semigroup (Group Monoid)

-- BEGIN: compact-coercion-diamond
structure CommMonoid extends Monoid where
  mul_comm : ∀ a b, mul a b = mul b a

structure CommGroup extends Group, CommMonoid

local instance : Coe Group Monoid := ⟨Group.toMonoid⟩
local instance : Coe CommMonoid Monoid := ⟨CommMonoid.toMonoid⟩
local instance : Coe CommGroup Group := ⟨CommGroup.toGroup⟩
local instance : Coe CommGroup CommMonoid := ⟨CommGroup.toCommMonoid⟩

example (G : CommGroup) :
    G.toGroup.toMonoid = G.toCommMonoid.toMonoid := rfl
-- END: compact-coercion-diamond

-- BEGIN: compact-coercion-application
def chosenUnit (M : Monoid) : M := M.one

example (G : CommGroup) : chosenUnit G = G.one := rfl
-- END: compact-coercion-application

end LeanBook.CompactCoercions
