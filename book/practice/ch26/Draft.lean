import Mathlib.Data.Set.Image

namespace LeanBook.Ch26.Practice

theorem image_inter_subset_draft {α β : Type*} (f : α → β) (s t : Set α) :
    f '' (s ∩ t) ⊆ f '' s ∩ f '' t := by
  rintro y ⟨x, hx, hxy⟩
  exact ⟨⟨x, hx.1, hxy⟩, ⟨x, hx.2, hxy⟩⟩

end LeanBook.Ch26.Practice
