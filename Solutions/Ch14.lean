namespace Solutions.Ch14

-- BEGIN: ch14-old-1-solution
example : ∀ n : Fin 6, n.val * n.val ≤ 25 := by decide
-- END: ch14-old-1-solution

-- BEGIN: ch14-old-2-solution
structure Rect where
  width : Nat := 1
  height : Nat := 1

def wide : Rect := { width := 5 }
def tall : Rect := { wide with height := 7 }

def IsSquare (r : Rect) : Prop := r.width = r.height

instance (r : Rect) : Decidable (IsSquare r) := Nat.decEq r.width r.height

example : IsSquare ⟨4, 4⟩ := by decide
example : ¬ IsSquare tall := by decide
-- END: ch14-old-2-solution

-- Bài 14.1 cho một mệnh đề có thể kiểm tra qua sáu giá trị của `Fin 6`.
-- Một mệnh đề với lượng từ trên toàn bộ `Nat` không có cách vét cạn
-- như vậy. Một chứng minh tổng quát có thể dùng quy nạp hay một bổ đề.

-- BEGIN: ch14-old-4-solution
inductive Div3 : Nat → Prop where
  | zero : Div3 0
  | step {n : Nat} : Div3 n → Div3 (n + 3)

theorem not_div3_one : ¬ Div3 1 := fun h => nomatch h
theorem not_div3_two : ¬ Div3 2 := fun h => nomatch h

theorem div3_of_step {n : Nat} : Div3 (n + 3) → Div3 n
  | .step h => h

def div3Dec : (n : Nat) → Decidable (Div3 n)
  | 0 => .isTrue .zero
  | 1 => .isFalse not_div3_one
  | 2 => .isFalse not_div3_two
  | n + 3 =>
      match div3Dec n with
      | .isTrue h => .isTrue (.step h)
      | .isFalse hn => .isFalse (fun h => hn (div3_of_step h))

instance (n : Nat) : Decidable (Div3 n) := div3Dec n

example : Div3 27 := by decide
example : ¬ Div3 100 := by decide
-- END: ch14-old-4-solution

-- Homework 7, câu 25.3(a). Quy nạp thay cho vét cạn toàn bộ Nat.
-- BEGIN: ch14-old-3-solution
theorem div3_mul (n : Nat) : Div3 (3 * n) := by
  induction n with
  | zero => exact .zero
  | succ n ih =>
      rw [Nat.mul_succ]
      exact .step ih

-- Câu 25.3(b). Khi trả .isTrue, thủ tục phải đưa ra chứng cứ của Div3 n.
-- Khi trả .isFalse, nó phải chứng minh Div3 n dẫn đến False.
-- Trong hai trường hợp, kết quả sai sẽ đòi hỏi một chứng cứ mâu thuẫn.
theorem div3Dec_correct (n : Nat) : decide (Div3 n) = true ↔ Div3 n :=
  decide_eq_true_iff
-- END: ch14-old-3-solution

end Solutions.Ch14
