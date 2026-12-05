/-! Lời giải Chương 4. -/

namespace Solutions.Ch04

section
variable {α : Type}

def pushFront (x : α) (xs : List α) : List α := x :: xs
end

-- Lean thêm đối số kiểu ẩn {α : Type} vào chữ ký.
#check pushFront

-- Kiểu đầu ở Type. Kiểu thứ hai lượng hóa qua cả Type nên ở Type 1.
#check (Nat → Nat)
#check ((A : Type) → A → A)

universe u

def idAt {A : Type u} (x : A) : A := x

example (p q : Prop) (h : p → q) (hp : p) : q := h hp

example (p q r : Prop) : (p → q) → (q → r) → p → r :=
  fun hpq hqr hp => hqr (hpq hp)

end Solutions.Ch04
