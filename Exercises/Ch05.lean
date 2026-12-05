import LeanBook.Ch05

/-! Bài tập Chương 5. Viết phần trả lời sau mỗi đề. -/

namespace Exercises.Ch05

-- 5.1. Dùng And.left và And.right để chứng minh
-- (p ∧ q) ∧ r → p ∧ (q ∧ r).
-- Gợi ý từ Homework 2, câu 3.1–3.5.

-- 5.2. Chứng minh (p ∨ q) ∨ r → p ∨ (q ∨ r) bằng Or.elim.
-- Dùng cùng ý để chứng minh (p ∨ q) → (p → r) → (q → r) → r.
-- Gợi ý từ Homework 2, câu 3.4–3.5.

-- 5.3. Viết chứng minh của (p ∨ q) ∧ (p ∨ r) → p ∨ (q ∧ r).
-- Gợi ý từ Homework 3, câu 1.2. Hãy xét hai vế của phép hội
-- lần lượt và tái sử dụng chứng minh của p khi có.

/-! Luyện theo Homework 2, phần 3. -/

-- 3.1. Dùng #check với And.intro, And.left và And.right.
-- Chỉ ra luật suy diễn mà mỗi chữ ký biểu diễn.
-- 3.2–3.3. Viết and_intro, and_elim_left, and_elim_right,
-- imp_elim và imp_intro dưới dạng định lý. Giải thích vì sao
-- viết hàm và áp dụng hàm đã đủ cho hai luật về phép kéo theo.
-- 3.4. Viết năm luật ở câu 2.4 dưới dạng định lý Lean với
-- Or.inl, Or.inr, Or.elim, False.elim và True.intro.
-- 3.5. Dựng thm1 : (A → B) → A → (B ∨ C),
-- thm2 : (A → False) → A → B và
-- thm3 : A ∨ B → (A → C) → C ∨ B.
-- 3.6. So sánh khai báo một hằng Nat và một chứng minh của True
-- bằng def và theorem. Kiểm tra kiểu của True ∧ False, Nat, Nat → Nat.
-- 3.7. Cho A : Prop và hyp_A : A bằng variable. So sánh
-- def usesHyp : A := hyp_A với theorem usesHyp' : A := hyp_A.
-- Làm rõ giả thiết của định lý trong chữ ký.

-- Khảo sát C. Dịch curry, uncurry và swapPair sang phép hội.
-- Chứng minh A ∧ A ↔ A rồi so sánh hai lần đi-về giữa Bool × Bool
-- và Bool khi giữ lại thành phần thứ nhất.

-- 5.4. Lean Compact Course, LeanSyntax.lean, bài 3–4.
-- Viết characteristic_function_of_first_summand :
-- {X Y : Type} → X ⊕ Y → Bool; trả true cho nhánh trái.
-- Tạo một giá trị nhánh phải của Nat ⊕ List String. Chạy #eval
-- với hàm vừa viết và LeanBook.Ch05.characteristic_function_of_second_summand.

end Exercises.Ch05
