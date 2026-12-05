/-! Bài tập Chương 8. Viết phần trả lời sau mỗi đề. -/

namespace Exercises.Ch08

-- 8.1. Viết một khối calc chứng minh
-- a + b + c = a + (c + b) với a b c : Nat.
-- Gợi ý từ Homework 4, câu 1.4 và phần 3.

-- 8.2. Cho a b c : A, hab : a = b và hbc : b = c.
-- Dùng Eq.subst với motive tường minh để chứng minh a = c.
-- Gợi ý từ Homework 4, câu 2.1.

-- 8.3. Định nghĩa halfTurn : Heading → Heading đổi north với south
-- và east với west. Chứng minh halfTurn (halfTurn Heading.east) = Heading.east.
-- Gợi ý từ Homework 4, câu 6.1–6.2.
inductive Heading where
  | north | east | south | west

end Exercises.Ch08
