namespace Exercises.Ch15

-- 15.1. Homework 7, câu 8. Với h : ∀ n : Nat, f n ≤ n, chứng minh
-- f 3 + f 5 ≤ 8. Giữ được cả hai trường hợp của h trong ngữ cảnh.
-- 15.2. Câu 14. Chứng minh (p ∨ q) ∧ r ↔ (p ∧ r) ∨ (q ∧ r).
-- Dùng constructor và một lần rintro ở mỗi chiều. Sau đó, dùng
-- #print and_or_distrib để đọc hạng chứng minh.
-- 15.3. Câu 17(a)–(b). Từ hx : 0 < x trên ℝ, chứng minh
-- 0 < x ∧ x ≤ x + 1 ∧ 0 ≤ x ^ 2 + 1. Dùng refine để tách mục tiêu.
-- Ở cách đầu, chọn giữa các tactic bằng <;> và first. Ở cách thứ hai,
-- thử một tactic trên cả ba mục tiêu bằng all_goals try rồi làm phần còn lại.
-- 15.4. Câu 3. Từ h : p → q, chứng minh ¬p ∨ q.
-- 15.5. Câu 9. Từ a % 2 = 1 và b % 2 = 1 trên ℤ, chứng minh (a + b) % 2 = 0.
-- 15.6. Câu 10. Từ n : ℕ và n ≠ 0, chứng minh ∃ k, n = k + 1.
-- 15.7. Câu 12. Cho h : ∀ x : ℕ, f x = 2 * x. Chứng minh f (f 1) = 4
-- bằng một lần gọi simp, rồi chứng minh chỉ với rw.
-- 15.8. Câu 16. Từ a ≤ 2*b và b ≤ 3 trên ℝ, chứng minh a ≤ 6
-- bằng chuỗi calc với các vế a, 2*b, 2*3 và 6.

end Exercises.Ch15
