import LeanBook.Ch26

namespace Solutions.Ch26

open LeanBook.Ch26

-- BEGIN: ch26-ex-1-solution
theorem preimage_inter_eq {α β : Type*} (f : α → β) (u v : Set β) :
    f ⁻¹' (u ∩ v) = f ⁻¹' u ∩ f ⁻¹' v :=
  rfl

example :
    ¬ Function.Injective constTrue ∧
      ∀ u v : Set Bool, constTrue ⁻¹' (u ∩ v) =
        constTrue ⁻¹' u ∩ constTrue ⁻¹' v := by
  constructor
  · intro hf
    have hsame : constTrue true = constTrue false := rfl
    exact Bool.noConfusion (hf hsame)
  · intro u v
    exact preimage_inter_eq constTrue u v
-- END: ch26-ex-1-solution

-- BEGIN: ch26-ex-2-solution
theorem injective_iff_preserves_intersections {α β : Type*} (f : α → β) :
    Function.Injective f ↔
      ∀ s t : Set α, f '' (s ∩ t) = f '' s ∩ f '' t := by
  constructor
  · intro hf s t
    exact image_inter_eq_of_injective f hf s t
  · intro h x y hxy
    have hmem : f x ∈ f '' ({x} : Set α) ∩ f '' ({y} : Set α) :=
      ⟨⟨x, rfl, rfl⟩, ⟨y, rfl, hxy.symm⟩⟩
    rw [← h {x} {y}] at hmem
    obtain ⟨z, hz, _⟩ := hmem
    have hzx : z = x := hz.1
    have hzy : z = y := hz.2
    exact hzx.symm.trans hzy
-- END: ch26-ex-2-solution

end Solutions.Ch26
