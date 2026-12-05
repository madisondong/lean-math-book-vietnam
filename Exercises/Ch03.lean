/-! Bài tập Chương 3. Viết phần trả lời sau mỗi đề. -/

namespace Exercises.Ch03

-- 3.1. Viết mySnd : (A B : Type) → A × B → B, rồi viết
-- mySndI với hai đối số kiểu ẩn. Thử cả hai trên (5, true).
-- Gợi ý từ Homework 1, câu 6.1–6.3.

-- 3.2. Viết hàm twice nhận một hàm f : A → A và trả về hàm hợp
-- f ∘ f. Thử với hàm cộng 5 trên Nat và phép đảo trên Bool.
-- Gợi ý từ Homework 1, phần 7.

-- 3.3. Với hai giá trị của b, kiểu kết quả dưới đây lần lượt
-- là Nat và Bool. Viết defaultFor : (b : Bool) → Result b bằng match.
def Result : Bool → Type := fun b => if b then Nat else Bool

end Exercises.Ch03
