import LeanBook.Ch23

namespace Solutions.Ch23
open LeanBook.Ch23

-- BEGIN: ch23-old-1-solution
example (n : Nat) : reaches 0 n = false := rfl

example : reaches 0 1 = false ∧ Collatz 1 := ⟨rfl, Collatz.one⟩
-- END: ch23-old-1-solution

-- 13 → 40 → 20 → 10 → 5 → 16 → 8 → 4 → 2 → 1.
-- Chín bước chuyển và một lượt nhận ra 1 cần mười lượt.
-- BEGIN: ch23-old-2-solution
example : reaches 9 13 = false := by decide

example : Collatz 13 := reaches_sound 10 13 (by decide)
-- END: ch23-old-2-solution

-- BEGIN: ch23-old-3-solution
theorem uptoEight : CollatzUpTo 8 :=
  checkNaive_sound 20 8 (by decide +kernel)

#print axioms uptoEight
-- END: ch23-old-3-solution

end Solutions.Ch23
