import LeanBook.Ch26.Practice.Draft
import LeanBook.Ch26.Practice.Showcase

namespace LeanBook.Ch26.Practice

theorem image_inter_eq_of_injective {α β : Type*} (f : α → β)
    (hf : Function.Injective f) (s t : Set α) :
    f '' (s ∩ t) = f '' s ∩ f '' t := by
  refine Set.Subset.antisymm (image_inter_subset_draft f s t) ?_
  rintro y ⟨⟨x, hxs, hx⟩, ⟨z, hzt, hz⟩⟩
  have hxz : x = z := hf (hx.trans hz.symm)
  subst z
  exact ⟨x, ⟨hxs, hzt⟩, hx⟩

theorem image_inter_eq_matches_showcase (α β : Type*) : ImageInterStatement α β := by
  unfold ImageInterStatement
  intro f hf s t
  exact image_inter_eq_of_injective f hf s t

#check image_inter_eq_matches_showcase
#print axioms image_inter_eq_matches_showcase

end LeanBook.Ch26.Practice
