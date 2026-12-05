/-! Lời giải Chương 3. -/

namespace Solutions.Ch03

-- BEGIN: ch03-old-1-solution
def mySnd (A B : Type) (pair : A × B) : B := pair.2
def mySndI {A B : Type} (pair : A × B) : B := pair.2

#eval mySnd Nat Bool (5, true)
#eval mySndI (5, true)
-- END: ch03-old-1-solution

-- BEGIN: ch03-old-2-solution
def twice {A : Type} (f : A → A) : A → A :=
  fun x => f (f x)

#eval twice (fun n : Nat => n + 5) 2
#eval twice Bool.not false
-- END: ch03-old-2-solution

-- BEGIN: ch03-old-3-solution
def Result : Bool → Type := fun b => if b then Nat else Bool

def defaultFor : (b : Bool) → Result b
  | true => (0 : Nat)
  | false => false

example : defaultFor true = (0 : Nat) := rfl
example : defaultFor false = false := rfl
-- END: ch03-old-3-solution

namespace Homework1

-- 6.1–6.3. @ cho phép viết đối số kiểu của mySndI. Khi gọi
-- thông thường, mySndI tự suy hai đối số kiểu từ đối số cặp.
#eval mySnd Nat Bool (5, true)
#eval mySnd String Nat ("Hà Nội", 8)
#eval mySnd _ _ (5, true)
#eval mySnd _ _ ("Hà Nội", 8)
#eval mySndI ("Hà Nội", 8)
#check @mySnd
#check @mySndI

-- 6.4. Hai lần hoán đổi khôi phục cả kiểu lẫn giá trị.
def swapPoly {A B : Type} (p : A × B) : B × A := (p.2, p.1)
#eval swapPoly (5, true)
#eval swapPoly ("Hà Nội", 8)
#check swapPoly ("Hà Nội", 8)
example {A B : Type} (p : A × B) : swapPoly (swapPoly p) = p := rfl

-- 6.5. Function.comp tổng quát hơn về mức vũ trụ.
def comp {A B C : Type} (f : B → C) (g : A → B) (a : A) : C := f (g a)
example (n : Nat) : comp Nat.succ (fun x => x + x) n =
    (Nat.succ ∘ fun x => x + x) n := rfl
#check @Function.comp

-- 6.6. Chữ ký của emptyList có một đối số kiểu ẩn. Vì không
-- truyền đối số dữ liệu nào, cần chỉ rõ đối số kiểu hoặc kiểu kết quả.
def emptyList {α : Type} : List α := []
/-- error: don't know how to synthesize implicit argument -/
#guard_msgs (substring := true) in
#eval emptyList
#eval @emptyList Nat
#eval (emptyList : List Nat)

-- 7.1–7.4. Mono.twice mong đợi một hàm Nat → Nat, trong khi
-- chính Mono.twice nhận một hàm làm đầu vào. twice₂ nâng một mức.
def addFive (n : Nat) : Nat := n + 5

namespace Mono
def twice (f : Nat → Nat) (n : Nat) : Nat := f (f n)
def twice₂ (g : (Nat → Nat) → (Nat → Nat)) (f : Nat → Nat) : Nat → Nat :=
  g (g f)

#eval twice (fun n => n * n) 2
#eval twice addFive 0
/-- error: Application type mismatch -/
#guard_msgs (substring := true) in
def wrong := twice twice
#check twice₂ twice
#eval twice₂ twice addFive 0

-- twice₂ twice₂ sai vì đối số của twice₂ phải biến Nat → Nat
-- thành Nat → Nat. twice₃ cần nhận một hàm có kiểu của twice₂.
/-- error: Application type mismatch -/
#guard_msgs (substring := true) in
def wrong₂ := twice₂ twice₂
abbrev L₂ := (Nat → Nat) → (Nat → Nat)
def twice₃ (g : L₂ → L₂) (f : L₂) : L₂ := g (g f)
end Mono

-- 7.5–7.7. Kiểu của đối số cho twice ngoài là Nat → Nat,
-- nên hàm được áp dụng hai lần có kiểu (Nat → Nat) → (Nat → Nat).
-- Tại lựa chọn α này, twice thực hiện đúng việc của Mono.twice₂.
-- Ta còn dùng twice tại Bool hoặc kiểu phù hợp khác.
#eval twice addFive 0
#eval twice Bool.not false
#check @twice (Nat → Nat) (@twice Nat)
#eval twice twice addFive 0
example (g : (Nat → Nat) → Nat → Nat) :
    @twice (Nat → Nat) g = Mono.twice₂ g := rfl

-- Khảo sát A. Khi |A| = a, |B| = b và |C| = c hữu hạn,
-- ba đẳng thức là (ab)c = a(bc), c^(ab) = (c^b)^a,
-- và (bc)^a = b^a * c^a. Các hạng sau thực hiện các ánh xạ.
def assocPoly {A B C : Type} (p : (A × B) × C) : A × (B × C) :=
  (p.1.1, p.1.2, p.2)
def unassocPoly {A B C : Type} (p : A × (B × C)) : (A × B) × C :=
  ((p.1, p.2.1), p.2.2)
def curryPoly {A B C : Type} (f : A × B → C) (a : A) (b : B) : C :=
  f (a, b)
def uncurryPoly {A B C : Type} (f : A → B → C) (p : A × B) : C :=
  f p.1 p.2
def split {A B C : Type} (f : A → B × C) : (A → B) × (A → C) :=
  (fun a => (f a).1, fun a => (f a).2)
def join {A B C : Type} (p : (A → B) × (A → C)) (a : A) : B × C :=
  (p.1 a, p.2 a)
example {A B C : Type} (p : (A × B) × C) : unassocPoly (assocPoly p) = p := rfl
example {A B C : Type} (p : A × (B × C)) : assocPoly (unassocPoly p) = p := rfl
example {A B C : Type} (f : A × B → C) : uncurryPoly (curryPoly f) = f := rfl
example {A B C : Type} (f : A → B → C) : curryPoly (uncurryPoly f) = f := rfl
example {A B C : Type} (f : A → B × C) : join (split f) = f := rfl
example {A B C : Type} (p : (A → B) × (A → C)) : split (join p) = p := rfl

namespace Church
-- C.1–C.3. Num phải lượng hóa qua Type nên có kiểu Type 1.
def Num : Type 1 := {α : Type} → (α → α) → α → α
def zero : Num := fun _ x => x
def two : Num := fun f x => f (f x)
def three : Num := fun f x => f (f (f x))
def four : Num := fun f x => f (f (f (f x)))
def toNat (n : Num) : Nat := n Nat.succ 0
#check Num
#eval (toNat zero, toNat three, toNat four, three addFive 0)

-- C.4–C.7. Lặp rồi lặp tiếp cho tổng. Lặp một hàm đã lặp cho tích.
-- Trong cexp, n lặp m trên kiểu α → α. Sau mỗi lần, số lần gọi f
-- được nhân với m. Bắt đầu bằng chính f nên sau n lần được m^n.
def csucc (n : Num) : Num := fun f x => f (n f x)
def cadd (m n : Num) : Num := fun f x => m f (n f x)
def cmul (m n : Num) : Num := fun f x => m (n f) x
def cexp (m n : Num) : Num := fun {α} f x => (n (α := α → α) (fun g => m g)) f x
example : toNat (csucc three) = 4 := rfl
example : toNat (cadd two three) = 5 := rfl
example : toNat (cmul two three) = 6 := rfl
example : toNat (cexp two three) = 8 := rfl

-- C.8. Cố định α = Nat vẫn viết được zero, one, two, toNat,
-- csucc, cadd và cmul theo cùng công thức. Công thức trực tiếp
-- của cexp cần nhấc lên α = Nat → Nat, nên mất khả năng đó.
-- Vẫn có thể định nghĩa phép mũ bằng cách đọc về Nat rồi lặp lại.
end Church

end Homework1

-- BEGIN: ch03-compact-zero-tuple
def Tuples (n : Nat) : Type := { xs : List Int // xs.length = n }

def «zero-tuple» (n : Nat) : Tuples n :=
  ⟨List.replicate n 0, List.length_replicate⟩

example : («zero-tuple» 3).1 = [0, 0, 0] := rfl
-- END: ch03-compact-zero-tuple

end Solutions.Ch03
