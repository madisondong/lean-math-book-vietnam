/-! Bài tập Chương 4. Viết phần trả lời sau mỗi đề. -/

namespace Exercises.Ch04

-- 4.1. Mở một section với variable {α : Type}. Định nghĩa
-- pushFront nhận x : α và xs : List α, trả về x :: xs.
-- Dùng #check ở ngoài section và cho biết Lean đã thêm đối số nào.
-- Gợi ý từ Homework 2, câu 1.1–1.5.

-- 4.2. Dự đoán kiểu của Nat → Nat và (A : Type) → A → A.
-- Kiểm tra kết quả. Viết một hàm đồng nhất nhận A : Type u với u
-- bất kỳ. Gợi ý từ Homework 1, câu 2.3, 6.7 và Homework 2, khảo sát A.

-- 4.3. Cho h : p → q và hp : p. Viết hạng có kiểu q.
-- Dùng cùng quy tắc để chứng minh (p → q) → (q → r) → p → r.
-- Gợi ý từ Homework 2, câu 2.1–2.7.

/-! Luyện theo Homework 1 và Homework 2. Các số là số câu nguồn. -/

-- Homework 1, 2.3 và 6.7–6.8. Tìm tên nghịch lý về tập mọi số thứ tự.
-- Dùng #check để so sánh các kiểu hàm lượng hóa qua Type với hàm
-- Nat × Bool → Nat. Giải thích cách ví dụ changeBool sửa kết luận 6.8.
-- Khảo sát B. Mã hóa Nat, Bool, String và kiểu hàm trong một kiểu
-- dữ liệu, viết hàm giải mã rồi nêu phạm vi của cách làm.

-- Homework 2, 1.1–1.3. Viết Explicit.swap, diagonal và prepend
-- với tham số kiểu tường minh, rồi viết lại trong Implicit. Gọi
-- prepend với kiểu ghi đủ, dấu _, đối số ẩn và tiền tố @.
-- 1.4. Viết mapPair, rồi thử trên cst kiểm tra một số có bằng 0.
-- 1.5. Với A B : Type, n : Nat, xs : List A, viết lại keep, pick,
-- addN, len, five bằng tham số trực tiếp. So sánh với chữ ký dùng variable.

-- Homework 2, 2.1–2.2. Viết dẫn xuất của
-- A → B, A → C ⊢ A → (B ∧ C); ⊢ A → B → A; A → B, B → C ⊢ A → C.
-- Xác định kiểu các chỗ cần điền trước khi viết hạng hoàn chỉnh.
-- 2.3. Chứng minh (A → B) → C ⊢ B → C,
-- A → (B ∧ C) ⊢ (A → B) ∧ (A → C), và
-- A → B, C → D ⊢ (A ∧ C) → (B ∧ D).
-- 2.4. Viết kiểu của hai luật dựng phép tuyển, luật khử phép tuyển,
-- luật khử False và luật dựng True trong mô hình Proof.
-- 2.5. Suy A → (B ∨ C) từ A → B; A → B từ A → False;
-- và C ∨ B từ A ∨ B cùng A → C.
-- 2.6. Viết một quy tắc hợp lệ khác và suy nó từ các luật đã có.
-- 2.7. Giả sử có luật sai Proof (A ∨ B) → Proof A. Chọn A, B
-- để dựng Proof False. Giải thích vì sao luật hai nhánh tránh lỗi này.

-- Homework 2, khảo sát A. Kiểm tra Prop, Sort 0, Sort 1, Sort 2.
-- Kiểm tra mức vũ trụ của các kiểu hàm trong lời giải và dự đoán
-- quy luật khi kiểu kết quả là mệnh đề hoặc kiểu dữ liệu.

end Exercises.Ch04
