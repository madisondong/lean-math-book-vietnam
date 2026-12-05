/-! Lời giải Chương 2. -/

namespace Solutions.Ch02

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

-- Bool × (Nat × Bool). Tích Bool × Bool có bốn giá trị vì mỗi
-- tọa độ có hai lựa chọn độc lập: (false, false), (false, true),
-- (true, false), (true, true).
#check (true, (3, false))

def swap (p : Bool × Nat) : Nat × Bool := (p.2, p.1)
#eval swap (true, 3)

def score (n k : Nat) : Nat := 2 * n + k
def scorePair (p : Nat × Nat) : Nat := score p.1 p.2
def atFour : Nat → Nat := score 4

#eval atFour 9
example : scorePair (4, 9) = 17 := rfl

end Solutions.Ch02
