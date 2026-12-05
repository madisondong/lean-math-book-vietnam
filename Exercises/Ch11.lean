import LeanBook.Ch10
import LeanBook.Ch11

namespace Exercises.Ch11

open LeanBook.Ch11

-- 11.1. Tạo một `Point` chỉ ghi trường `y := 5`. Tính `sumFields`.
-- 11.2. Chứng minh `liftY` tăng tọa độ thứ hai lên một đơn vị.
-- 11.3. Dựng `Bundled.Group` có kiểu nền `Unit`.

-- 11.4. Homework 5, câu 1.4–1.8. Viết lại False.elim và Exists.elim,
-- dựng chứng cứ tồn tại n+n = 4, phân phối tồn tại qua một phép hội.
-- Để bác bỏ chiều ngược, dùng hai nhân chứng Bool khác nhau.

-- 11.5. Homework 5, câu 5.1–5.6. Đóng gói một phép toán kết hợp
-- với hai luật đơn vị trên kiểu đã cho. Dựng additionMonoid,
-- listMonoid, productMonoid, countAndList, opposite, functionMonoid.
-- Chứng minh opposite_opposite và one_unique.

-- 11.6. Homework 5, câu 6.1–6.3. Ngoài trivialGroup ở bài 11.3,
-- chứng minh left_cancel, mul_inv và mul_one từ các luật bên trái.

-- 11.7. Homework 6, câu 1–5. Từ cấu trúc Semigroup trong chương,
-- chứng minh monoid_is_monoid, mở rộng Group thành Ab, và chứng minh
-- one_unique, idemp_eq_one cùng hai luật khử.

-- 11.8. Homework 7, câu 24.1–24.2. Trên Rect, khai báo unitSquare
-- 1 × 1, wide kích thước 5 × 1 và tall lấy từ wide với chiều cao 7.
-- Chỉ điền trường cần thiết, rồi viết Rect.area bằng mẫu tên trường.

-- Lean Compact Course, buổi 3, tr. 18.
-- Dùng LeanBook.Ch10.Vec. Viết toSizedList và toVec giữa
-- Vec X n và SizedList X n. Chứng minh hai hàm ngược nhau.
-- Hãy xét cả những trường hợp độ dài trái với dạng của danh sách.
abbrev SizedList (X : Type) (n : Nat) := { xs : List X // xs.length = n }

-- Lean Compact Course, buổi 4, AlgebraicStructures.lean, bài 4.
-- Dùng các kiểu trong LeanBook.Ch11.Semigroup. Viết
-- customMonoidToSemigroup : Monoid → Semigroup bằng bốn trường của nửa nhóm.
-- Chứng minh customMonoidToSemigroup = Monoid.toSemigroup.

end Exercises.Ch11
