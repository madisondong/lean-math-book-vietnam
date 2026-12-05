import LeanBook.CategoryExample
import LeanBook.FixedPoint

set_option autoImplicit false

namespace Solutions.Projects

-- BEGIN: project-ex-map-iso
open CategoryTheory in
def k4_11 {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {X Y : C} (e : X ≅ Y) : F.obj X ≅ F.obj Y where
  hom := F.map e.hom
  inv := F.map e.inv
  hom_inv_id := by rw [← F.map_comp, e.hom_inv_id, F.map_id]
  inv_hom_id := by rw [← F.map_comp, e.inv_hom_id, F.map_id]
-- END: project-ex-map-iso

open Set

-- BEGIN: project-ex-fixed-endpoint
def f (_ : ℝ) : ℝ := 0

example : ContinuousOn f (Icc 0 1) := continuousOn_const

example : MapsTo f (Icc 0 1) (Icc 0 1) :=
  fun _ _ => left_mem_Icc.mpr zero_le_one

example : ∃ c ∈ Icc (0 : ℝ) 1, f c = c :=
  ⟨0, left_mem_Icc.mpr zero_le_one, rfl⟩

example : ¬ ∃ c ∈ Ioo (0 : ℝ) 1, f c = c := by
  rintro ⟨c, hc, hfix⟩
  exact (ne_of_gt hc.1) hfix.symm
-- END: project-ex-fixed-endpoint

end Solutions.Projects
