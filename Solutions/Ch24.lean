import LeanBook.Ch24

namespace Solutions.Ch24
open LeanBook.Ch23 LeanBook.Ch24

-- BEGIN: ch24-old-1-solution
example (fuel : Nat) : checkFast fuel 0 = true := rfl

example (fuel : Nat) : checkFast fuel 1 = true := rfl
-- END: ch24-old-1-solution

-- Với n = 4 và count = 3, nếu 1–3 đã thỏa Collatz và phép chạy
-- thành công, ta suy ra tính chất cho 1–6. Các số mới kiểm tra là 4–6.
-- BEGIN: ch24-old-2-solution
example (fuel : Nat) (hsmall : ∀ j, 0 < j → j < 4 → Collatz j)
    (h : checkFrom fuel 3 4 = true) : ∀ j, 0 < j → j < 7 → Collatz j :=
  checkFrom_sound fuel 3 4 hsmall (by decide) h

theorem uptoTen : CollatzUpTo 10 :=
  checkFast_sound 30 10 (by decide +kernel)

#print axioms uptoTen
-- END: ch24-old-2-solution

-- Khi so sánh thời gian, giữ nguyên fuel, N và môi trường chạy.
-- Ghi cả hai giá trị Bool trước khi so sánh thời gian.

end Solutions.Ch24
