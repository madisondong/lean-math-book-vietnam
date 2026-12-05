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

/-! Luyện theo Homework 1. Các số dưới đây là số của đề nguồn. -/

-- 6.1–6.3. Thử mySnd và mySndI với Nat × Bool và String × Nat.
-- Thử cả đối số kiểu viết đủ, dấu _, và dạng ẩn. So sánh chữ ký
-- in bởi #check @mySnd và #check @mySndI.
-- 6.4. Viết swapPoly : {A B : Type} → A × B → B × A. Thử trên
-- hai cặp khác kiểu và đọc kiểu sau một hoặc hai lần hoán đổi.
-- 6.5. Viết comp đa hình và đối chiếu với Function.comp.
-- 6.6. Định nghĩa emptyList có kiểu {α : Type} → List α.
-- Tìm hai cách cho Lean biết kiểu phần tử khi chạy #eval.
-- 7.1–7.4. Dựng Mono.twice trên Nat → Nat, thử twice twice,
-- rồi dựng twice₂ trên kiểu hàm cao hơn. Dự đoán lần thử twice₂ twice₂.
-- Viết kiểu của twice₃ và đối chiếu thân hàm qua ba mức.
-- 7.5–7.7. Viết twice đa hình. Tính twice twice addFive 0
-- và kiểm tra với @ kiểu mà lời gọi ngoài cùng nhận được.
-- Giải thích cách thu lại Mono.twice₂ từ một trường hợp của twice.

-- Khảo sát A. Dựng các cặp hàm ngược nhau cho đổi ngoặc kiểu tích,
-- currying và tách một hàm trả về cặp thành một cặp hàm.
-- Nêu đẳng thức số đếm tương ứng với mỗi cặp.

-- Khảo sát C. Biểu diễn số bằng Num := {α : Type} → (α → α) → α → α.
-- C.1–C.3. Dựng three, four, đọc mức của Num và viết toNat.
-- C.4–C.7. Viết csucc, cadd, cmul, cexp. Thử trên hai và ba,
-- rồi giải thích cách truyền hàm trong cexp.
-- C.8. Xét cách viết tương ứng khi cố định α = Nat.

-- 3.4. Lean Compact Course, buổi 3, tr. 15.
-- Viết «zero-tuple» : (n : Nat) → Tuples n dùng List.replicate
-- và List.length_replicate. Kiểm tra danh sách nhận được tại n = 3.
def Tuples (n : Nat) : Type := { xs : List Int // xs.length = n }

end Exercises.Ch03
