import LeanBook.Ch24

namespace Solutions.Ch24
open LeanBook.Ch23 LeanBook.Ch24

example (fuel : Nat) : checkFast fuel 0 = true := rfl

example (fuel : Nat) : checkFast fuel 1 = true := rfl

-- Với n = 4 và count = 3, nếu 1–3 đã thỏa Collatz và phép chạy
-- thành công, ta suy ra tính chất cho 1–6. Các số mới kiểm tra là 4–6.
theorem uptoTen : CollatzUpTo 10 :=
  checkFast_sound 30 10 (by decide +kernel)

#print axioms uptoTen

-- Khi so sánh thời gian, giữ nguyên fuel, N và môi trường chạy.
-- Ghi cả hai giá trị Bool trước khi so sánh thời gian.

end Solutions.Ch24
