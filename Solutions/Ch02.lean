/-! Lời giải Chương 2. -/

namespace Solutions.Ch02

-- BEGIN: ch02-old-1-solution
namespace Board
namespace Score
def number : Nat := 7
end Score
end Board

#eval Board.Score.number

section
open Board
#eval Score.number
end
-- END: ch02-old-1-solution

-- Bool × (Nat × Bool). Tích Bool × Bool có bốn giá trị vì mỗi
-- tọa độ có hai lựa chọn độc lập: (false, false), (false, true),
-- (true, false), (true, true).
-- BEGIN: ch02-old-2-solution
#check (true, (3, false))

def swap (p : Bool × Nat) : Nat × Bool := (p.2, p.1)
#eval swap (true, 3)
-- END: ch02-old-2-solution

-- BEGIN: ch02-old-3-solution
def score (n k : Nat) : Nat := 2 * n + k
def scorePair (p : Nat × Nat) : Nat := score p.1 p.2
def atFour : Nat → Nat := score 4

#eval atFour 9
example : scorePair (4, 9) = 17 := rfl
-- END: ch02-old-3-solution

namespace Homework1

-- 1.4
namespace A
namespace B
def v : Nat := 5
end B
end A
namespace C.D
def v : Nat := 5
end C.D
#eval A.B.v
#eval C.D.v

-- 1.5
namespace North
def count : Nat := 5
end North
namespace South
def count : Nat := 6
end South
section
open North South
#check count
/-- error: Ambiguous term -/
#guard_msgs (substring := true) in
#check (count : Nat)
/-- error: Ambiguous term -/
#guard_msgs (substring := true) in
#eval count
#eval North.count
#eval South.count
end
-- #check trần có thể in một ứng viên, còn #eval báo mơ hồ.
-- Tên đầy đủ tránh phụ thuộc vào cách mỗi lệnh phân giải tên.

-- 1.6. Đường dẫn gốc gọi đúng khai báo dù có tên ngắn bị che.
def m : Nat := 8
namespace Inner
def m : Nat := 13
#eval m
#eval _root_.Solutions.Ch02.Homework1.m
end Inner

-- 2.1–2.2. Hai lệnh đầu in Type. Phép so sánh có kiểu Prop.
-- #eval dùng thủ tục quyết định của phép so sánh và in true.
#check Nat × Bool × Nat
#check Nat → Bool
#check (3 + 4) * 2 > 10
#eval (3 + 4) * 2 > 10
#check Type
#check Type 1
#check Type 2
-- Nói chung Type u có kiểu Type (u + 1).

-- 3.1
def ff : Bool × Bool := (false, false)
def ft : Bool × Bool := (false, true)
def tf : Bool × Bool := (true, false)
def tt : Bool × Bool := (true, true)

-- 3.2. Hai cột là f false và f true. Mỗi cặp trên xuất hiện
-- đúng một lần. Hai hàm khác cột khác nhau tại đầu vào của cột đó.
-- Hai đầu vào đã bao quát Bool, nên bảng liệt kê mọi hàm.
def allFalse : Bool → Bool := fun _ => false
def ident : Bool → Bool := fun b => b
def flip : Bool → Bool := Bool.not
def allTrue : Bool → Bool := fun _ => true
def tableRow (f : Bool → Bool) : Bool × Bool := (f false, f true)
#eval [tableRow allFalse, tableRow ident, tableRow flip, tableRow allTrue]

-- 3.3. Unit và Nat → Unit có đúng một phần tử. Unit → Nat
-- tương ứng với Nat qua giá trị tại (). Bool → Nat tương ứng với Nat × Nat
-- qua hai giá trị tại false và true. Hai kiểu sau vô hạn đếm được.
-- (Bool → Bool) → Bool có 2^4 = 16 phần tử. Với kiểu hữu hạn,
-- |A × B| = |A| * |B| và |A → B| = |B|^|A|. Mỗi đầu vào trong A
-- cho một lựa chọn trong B, đúng như ký hiệu B^A.

-- 4.1–4.3
def profile : Nat × Bool × String := (21, false, "An")
#eval (profile.1, profile.2.1, profile.2.2)
#eval (profile.fst, profile.snd.fst, profile.snd.snd)
def swap (p : Nat × Nat) : Nat × Nat := (p.2, p.1)
#eval swap (1, 5)
#eval swap (swap (1, 5))
def assoc (p : (Nat × Nat) × Nat) : Nat × (Nat × Nat) :=
  (p.1.1, (p.1.2, p.2))
def unassoc (p : Nat × (Nat × Nat)) : (Nat × Nat) × Nat :=
  ((p.1, p.2.1), p.2.2)
#eval assoc ((1, 2), 3)
#eval unassoc (assoc ((1, 2), 3))
-- Lean in phẳng tích lồng bên phải. Hai hàm giữ nguyên ba tọa độ.
example (p : (Nat × Nat) × Nat) : unassoc (assoc p) = p := rfl
example (p : Nat × (Nat × Nat)) : assoc (unassoc p) = p := rfl

-- 5.1–5.4
def square : Nat → Nat := fun x => x * x
def squareLambda : Nat → Nat := λ x => x * x
def allEqual (a b c : Nat) : Bool := a == b && b == c
def allEqual' (p : Nat × Nat × Nat) : Bool := allEqual p.1 p.2.1 p.2.2
#eval (allEqual 5 5 5, allEqual 5 5 6)
#eval (allEqual' (5, 5, 5), allEqual' (5, 5, 6))
def incr (n : Nat) : Nat := n + 1
def dbl (n : Nat) : Nat := n + n
#eval ((incr ∘ dbl) 5, (dbl ∘ incr) 5)
-- Hai kết quả lần lượt là 2n + 1 và 2n + 2 với mọi n.
def mult (a b : Nat) : Nat := a * b
def mult' (p : Nat × Nat) : Nat := p.1 * p.2
def curryNat (f : Nat × Nat → Nat) (a b : Nat) : Nat := f (a, b)
def uncurryNat (f : Nat → Nat → Nat) (p : Nat × Nat) : Nat := f p.1 p.2
example (a b : Nat) : curryNat (uncurryNat mult) a b = mult a b := rfl
example (p : Nat × Nat) : uncurryNat (curryNat mult') p = mult' p := rfl

end Homework1

end Solutions.Ch02
