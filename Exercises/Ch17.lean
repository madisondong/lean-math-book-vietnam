-- Bài tập Chương 17. Dùng import Mathlib khi thử các tên.
--
-- 17.1. Tìm bổ đề để chứng minh A ∩ (A ∪ B) = A, với A B : Set ℕ.
-- Chứng minh |a| - |b| ≤ |a + b|, với a b : ℝ, bằng bổ đề phù hợp.
-- Ghi lại tên và cách tìm.
--
-- 17.2. Đọc kiểu của min_le_left, abs_of_nonneg và mul_pos. Viết một
-- ứng dụng cụ thể trên ℝ cho mỗi bổ đề.
--
-- 17.3. Chứng minh (∑ i ∈ Finset.range n, 2 * i) = n * (n - 1)
-- với n : ℕ. Vì chỉ số bắt đầu tại 0 nên số hạng đầu là 0.

-- 17.4 mở rộng từ Lecture 17. Kiểm tra Nat.even_pow' và giải thích
-- vì sao không thể bỏ điều kiện số mũ khác 0. Xem ví dụ even_square.

-- 17.5. BGSMath, Exercises3.lean, câu 2.7.
-- Khai báo a2_7 dùng linarith để chứng minh x^2 < x, với x : ℝ
-- và ba giả thiết h1 : 0 < x, h2 : x < 1, h3 : 1 < x.
-- Khai báo này có giải đúng đề 0 < x < 1 ⇒ x^2 < x không?
-- Giải thích, sửa nếu cần và chạy #print axioms.
