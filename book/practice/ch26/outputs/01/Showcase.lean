import Mathlib.Data.Set.Image

namespace LeanBook.Ch26.Practice

open Set

def ImageInterStatement (α β : Type*) : Prop :=
  ∀ (f : α → β), Function.Injective f →
    ∀ (s t : Set α), f '' (s ∩ t) = f '' s ∩ f '' t

end LeanBook.Ch26.Practice
