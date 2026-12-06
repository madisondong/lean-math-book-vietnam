import Mathlib.Data.Set.Image

namespace LeanBook.Ch26.Practice

/-- Phát biểu đẳng thức về ảnh của giao trong `paper.tex`. -/
def ImageInterStatement (α β : Type*) : Prop :=
  ∀ f : α → β, Function.Injective f →
    ∀ s t : Set α, f '' (s ∩ t) = f '' s ∩ f '' t

end LeanBook.Ch26.Practice
