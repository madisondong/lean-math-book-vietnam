import LeanBook.Ch23

namespace Solutions.Ch23
open LeanBook.Ch23

example (n : Nat) : reaches 0 n = false := rfl

-- 13 → 40 → 20 → 10 → 5 → 16 → 8 → 4 → 2 → 1.
-- Chín bước chuyển và một lượt nhận ra 1 cần mười lượt.
example : Collatz 13 := reaches_sound 10 13 (by decide)

theorem uptoEight : CollatzUpTo 8 :=
  checkNaive_sound 20 8 (by decide +kernel)

#print axioms uptoEight

end Solutions.Ch23
