namespace Exercises.Ch14

-- 14.1. Homework 7, câu 4. Dùng decide để chứng minh
-- ∀ n : Fin 6, n.val * n.val ≤ 25.
-- 14.2. Câu 25.1. Khai báo Rect, tall : Rect có cạnh 5 và 7, rồi
-- định nghĩa IsSquare. Dùng Nat.decEq để dựng thể hiện Decidable,
-- chứng minh hình 4 × 4 vuông và tall không vuông.
-- 14.3. Câu 25.3(a). Vì sao cách vét cạn Fin 6 không áp dụng được
-- cho ∀ n : ℕ, Div3 (3 * n)? Chứng minh mệnh đề ấy bằng quy nạp.
-- Câu 25.3(b). Vì sao div3Dec mang chứng cứ không thể trả lời sai
-- theo cách của is_evil trong Attempt1?
-- 14.4. Câu 25.2. Khai báo Div3 với cơ sở ở 0 và bước cộng 3.
-- Chứng minh not_div3_one, not_div3_two, div3_of_step rồi định nghĩa
-- div3Dec, đăng ký thể hiện Decidable, kiểm tra Div3 27 và ¬ Div3 100.

end Exercises.Ch14
