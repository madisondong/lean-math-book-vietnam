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

-- 8.4. Homework 4, câu 1.1–1.10. Viết hạng chứng minh cho mỗi câu.
-- 1.1. Từ a + b = c suy ra b + a = c.
-- 1.2. Chứng minh a * 1 + 0 * b = a.
-- 1.3. Từ a = b + c suy ra a * d = b * d + c * d.
-- 1.4. Chứng minh a + b + c = a + (c + b).
-- 1.5. Chứng minh (a + b) + c = (b + a) + c.
-- 1.6. Chứng minh a * (b * c) = b * (a * c) qua hai luật
-- kết hợp và giao hoán của phép nhân.
-- 1.7. Viết a ^ 2 dưới dạng a * a.
-- 1.8. Từ a + c = c + b suy ra a = b.
-- 1.9. Tìm n sao cho a + b + n = a + (b + c).
-- 1.10. Chứng minh (∀ n : Nat, a + n = n + b) ↔ a = b.

-- 8.5. Homework 4, câu 2.2–2.4. Mỗi lần dùng Eq.subst,
-- ghi motive tường minh.
-- 2.2. Từ n = m suy ra m + 1 = n + 1.
-- 2.3. Từ a = b và ∀ y, R a y suy ra ∀ y, R b y.
-- 2.4. Chứng minh (∃ x : A, x = a ∧ P x) ↔ P a.

-- 8.6. Homework 4, câu 3.1–3.6. Viết mỗi lập luận thành chuỗi calc.
-- 3.1. x = y + 1, y = z*z ⊢ x = z*z + 1.
-- 3.2. x = 2*x-1 ⊢ x = 2*(2*x-1)-1.
-- 3.3. Khai triển (a+1)*(b+1) thành a*b+a+b+1.
-- 3.4. x + y = 10, y = 2*x ⊢ 3*x = 10.
-- 3.5. Với f 0 = 1 và ∀ n, f (n+1) = f n + 2, tính f 3.
-- 3.6. Cho phép toán kết hợp với đơn vị e. Từ m a b = e và
-- m b c = e, chứng minh a = c.

-- 8.7. Homework 4, câu 5.1–5.5. Viết lại lần lượt 1.7, 1.3,
-- 1.4, 1.6, 1.5 bằng have, match ... with, show ... from, calc, ▸.

-- 8.8. Homework 4, câu 6.1–6.4. Tạo kiểu Signal với các hàm dựng
-- red, amber và green. Định nghĩa next chạy chu trình đỏ, xanh, vàng.
-- Kiểm tra ba bước từ red bằng rfl. Chứng minh three_steps cho mọi
-- tín hiệu rồi dùng nó để đưa P (next (next (next s))) về P s
-- trong cả hai chiều của mệnh đề tồn tại tương ứng.

-- 8.9. Homework 4, câu 7.1–7.4. Định nghĩa curry, uncurry đa hình.
-- Chứng minh mỗi phép đi rồi về trước ở từng đối số, sau đó ở cấp
-- hàm qua funext. Cuối cùng viết chúng thành hai đẳng thức hợp với id.

-- 8.10. Homework 4, câu 9.1–9.6. Với Indisc a b := ∀ P, P a → P b,
-- chứng minh tương đương với a = b, tính đối xứng và biến thể dùng
-- P a ↔ P b. Cho phản ví dụ với một P cố định. Định nghĩa LEq
-- theo cùng công thức, rồi chứng minh refl, subst, symm, trans, congr
-- chỉ từ định nghĩa LEq.

end Exercises.Ch08
