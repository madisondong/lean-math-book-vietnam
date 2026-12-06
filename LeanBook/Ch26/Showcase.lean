-- BEGIN: ch26-showcase
import Mathlib.Data.Set.Image

namespace LeanBook.Ch26

/-- Phát biểu đích về ảnh của giao qua một hàm đơn ánh. -/
def ImageInterStatement (α β : Type*) : Prop :=
  ∀ f : α → β, Function.Injective f →
    ∀ s t : Set α, f '' (s ∩ t) = f '' s ∩ f '' t

end LeanBook.Ch26
-- END: ch26-showcase
