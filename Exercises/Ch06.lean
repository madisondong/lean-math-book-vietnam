/-! Bài tập Chương 6. Viết phần trả lời sau mỗi đề. -/

namespace Exercises.Ch06

-- 6.1. Chứng minh p ∧ (p ∨ q) ↔ p bằng Iff.intro.
-- Gợi ý từ Homework 3, câu 1.5.

-- 6.2. Chứng minh ¬¬¬p ↔ ¬p mà không dùng Classical.em.
-- Gợi ý từ Homework 3, câu 1.10. Trong mỗi chiều, hãy viết
-- kiểu của giả thiết phủ định bằng một mũi tên tới False.

-- 6.3. Chứng minh ¬ (p ∨ q) ↔ ¬p ∧ ¬q mà không dùng Classical.em.
-- Đối chiếu với Homework 3, câu 6 về phủ định của phép hội.

-- 6.4. Dùng Classical.em q để chứng minh ¬ (p ∧ q) → ¬p ∨ ¬q
-- và kiểm tra phụ thuộc của chứng minh bằng #print axioms.
-- Gợi ý từ Homework 3, câu 6.1–6.2.

/-! Luyện theo Homework 3. Các số dưới đây là số của đề nguồn. -/

-- 1.1–1.2. Chứng minh hai luật phân phối của ∧ đối với ∨ và của ∨ đối với ∧.
-- 1.3–1.4. Chứng minh ¬ (p ∧ ¬p) và (p → ¬p) → ¬p.
-- 1.5–1.6. Chứng minh hai luật hấp thụ p ∧ (p ∨ q) ↔ p và p ∨ (p ∧ q) ↔ p.
-- 1.7–1.8. Chứng minh ¬p ∨ ¬q → ¬ (p ∧ q), rồi tìm phản ví dụ
-- cho ¬ (p ∧ q) ↔ ¬p ∧ ¬q.
-- 1.9–1.10. Chứng minh bắc cầu của ↔ và ¬¬¬p ↔ ¬p.
-- 3.1–3.5. Viết lại các câu 1.1, 1.2, 1.4, 1.6, 1.9 theo thứ tự với
-- have, ⟨…⟩, absurd, .elim và show ... from.
-- 4. Dựng hai chứng minh của p ∧ q → p ∨ q bằng cách chọn hai vế.
-- Tổng quát từng chứng minh với một mệnh đề r, rồi so sánh
-- hai chứng minh của cùng mệnh đề bằng rfl và giải thích vai trò của @.
-- 5. Viết chứng minh ¬¬ (p ∨ ¬p) trong logic kiến thiết.
-- Dùng khử phủ định kép để suy bài trung, rồi kiểm tra các tiên đề.
-- 6.1–6.3. Phát biểu bằng lời và chứng minh chiều cổ điển của De Morgan.
-- Phân biệt khả năng kiểm tra chứng minh và khả năng chạy thủ tục quyết định.

-- Khảo sát A. Thử trả về Boolean bằng cách tách Classical.em p.
-- Giải thích chẩn đoán và dựng một hàm noncomputable bằng Classical.choice.
-- Khảo sát B. Chứng minh các nguyên lý bài trung, khử phủ định kép
-- và Peirce tương đương khi lượng hóa qua mọi mệnh đề. Xét lại từng
-- chiều khi chỉ giữ p, q cố định. Khảo sát C thuộc phần mô hình Chương 7.

end Exercises.Ch06
