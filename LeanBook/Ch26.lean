import Mathlib.Data.Set.Image

namespace LeanBook.Ch26

-- BEGIN: ch26-image-draft
theorem image_inter_subset_draft {α β : Type*} (f : α → β) (s t : Set α) :
    f '' (s ∩ t) ⊆ f '' s ∩ f '' t := by
  rintro y ⟨x, hx, hxy⟩
  exact ⟨⟨x, hx.1, hxy⟩, ⟨x, hx.2, hxy⟩⟩
-- END: ch26-image-draft

-- BEGIN: ch26-image-counterexample
def constTrue (_ : Bool) : Bool := true

theorem const_true_image_inter_ne :
    constTrue '' (({true} : Set Bool) ∩ {false}) ≠
      constTrue '' {true} ∩ constTrue '' {false} := by
  intro h
  have hy : true ∈ constTrue '' {true} ∩ constTrue '' {false} :=
    ⟨⟨true, rfl, rfl⟩, ⟨false, rfl, rfl⟩⟩
  rw [← h] at hy
  obtain ⟨x, hx, _⟩ := hy
  have hxt : x = true := hx.1
  have hxf : x = false := hx.2
  exact Bool.noConfusion (hxt.symm.trans hxf)
-- END: ch26-image-counterexample

-- BEGIN: ch26-image-correct
theorem image_inter_eq_of_injective {α β : Type*}
    (f : α → β) (hf : Function.Injective f) (s t : Set α) :
    f '' (s ∩ t) = f '' s ∩ f '' t := by
  apply Set.Subset.antisymm (image_inter_subset_draft f s t)
  rintro y ⟨⟨a, ha, hay⟩, ⟨b, hb, hby⟩⟩
  have hab : a = b := hf (hay.trans hby.symm)
  have hat : a ∈ t := hab.symm ▸ hb
  exact ⟨a, ⟨ha, hat⟩, hay⟩
-- END: ch26-image-correct

-- BEGIN: ch26-axioms
#print axioms image_inter_subset_draft
#print axioms image_inter_eq_of_injective
-- END: ch26-axioms

end LeanBook.Ch26
