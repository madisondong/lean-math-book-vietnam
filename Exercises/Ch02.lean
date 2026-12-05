/-! Bài tập Chương 2. Viết phần trả lời sau mỗi đề. -/

namespace Exercises.Ch02

-- 2.1. Tạo hai không gian tên lồng nhau bằng hai lệnh namespace.
-- Trong khối trong cùng, khai báo một hằng number : Nat := 7.
-- Sau khi đóng hai khối, dùng tên đầy đủ để chạy #eval.
-- Nêu tên dùng được khi chỉ mở không gian tên ngoài cùng.
-- Gợi ý từ Homework 1, câu 1.4–1.6.

-- 2.2. Dự đoán kiểu của (true, (3, false)). Liệt kê các phần tử
-- của Bool × Bool. Viết swap : Bool × Nat → Nat × Bool và thử trên (true, 3).
-- Gợi ý từ Homework 1, câu 2.1, 3.1 và 4.2.

-- 2.3. Viết hai hàm tính 2 * n + k, một hàm nhận n và k lần lượt,
-- một hàm nhận cặp (n, k). Từ hàm thứ nhất, cố định n = 4 và tính kết
-- quả khi k = 9. Gợi ý từ Homework 1, câu 5.1–5.4.

/-! Luyện theo Homework 1. Các số dưới đây là số của đề nguồn. -/

-- 1.4. Dựng tên ba thành phần bằng một lệnh namespace chứa dấu
-- chấm. So sánh với hai khối lồng nhau.
-- 1.5. Tạo North và South, mỗi nơi có count : Nat. Mở cả hai,
-- so sánh #check count với #check (count : Nat) và #eval count.
-- Gọi từng hằng bằng tên đầy đủ.
-- 1.6. Tạo m ở ngoài và m trong một khối mới. Gọi cả hai từ trong
-- khối đó. Giải thích vì sao đường dẫn từ gốc hữu ích.
-- 2.1. Dự đoán #check cho Nat × Bool × Nat, Nat → Bool và
-- (3 + 4) * 2 > 10. Dùng #eval cho phép so sánh và giải thích.
-- 2.2. Kiểm tra Type, Type 1 và Type 2; nêu quy luật.
-- 3.1. Viết bốn cặp Boolean với ghi kiểu tường minh.
-- 3.2. Viết mọi hàm Bool → Bool. Dùng bảng hai đầu vào để
-- phân biệt chúng và giải thích vì sao bảng đã đủ.
-- 3.3. Đếm các phần tử của Unit, Nat → Unit, Unit → Nat, Bool → Nat
-- và (Bool → Bool) → Bool. Nêu công thức đếm cho kiểu tích và kiểu hàm;
-- liên hệ công thức với B^A, tập các hàm từ A đến B.
-- 4.1. Dựng một bộ ba Nat × Bool × String. Lấy ba thành phần
-- bằng hai cách viết phép chiếu.
-- 4.2. Viết swap trên Nat × Nat; thử áp dụng hai lần.
-- 4.3. Viết assoc, unassoc để đổi ngoặc giữa hai tích ba kiểu Nat.
-- So sánh cách in và giải thích vì sao hai ánh xạ ngược nhau.
-- 5.1. Viết square bằng fun và bằng λ.
-- 5.2. Viết allEqual và allEqual' kiểm tra ba số tự nhiên có bằng nhau,
-- lần lượt ở kiểu hàm ba đối số và kiểu hàm nhận bộ ba. Dùng ==, &&
-- rồi kiểm tra cả hai kết quả Boolean cho mỗi hàm.
-- 5.3. Với incr tăng một và dbl nhân đôi, thử hai thứ tự hợp hàm
-- tại 5. Chứng minh hoặc bác bỏ sự tồn tại của một đầu vào cho cùng kết quả.
-- 5.4. Viết curryNat và uncurryNat rồi kiểm tra cả hai lần đi-về
-- với mult và mult' trên các đầu vào cụ thể.

end Exercises.Ch02
