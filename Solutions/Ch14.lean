namespace Solutions.Ch14

example : ∀ n : Fin 6, n.val ^ 2 ≤ 25 := by decide

structure Rect where
  width : Nat
  height : Nat

def IsSquare (r : Rect) : Prop := r.width = r.height

instance (r : Rect) : Decidable (IsSquare r) := Nat.decEq r.width r.height

example : IsSquare ⟨4, 4⟩ := by decide
example : ¬ IsSquare ⟨4, 7⟩ := by decide

-- Bài 14.1 cho một mệnh đề có thể kiểm tra qua sáu giá trị của `Fin 6`.
-- Một mệnh đề với lượng từ trên toàn bộ `Nat` không có cách vét cạn
-- như vậy. Một chứng minh tổng quát có thể dùng quy nạp hay một bổ đề.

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

end Solutions.Ch14
