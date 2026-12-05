/-! Lời giải Chương 4. -/

namespace Solutions.Ch04

-- BEGIN: ch04-old-1-solution
section
variable {α : Type}

def pushFront (x : α) (xs : List α) : List α := x :: xs
end

-- Lean thêm đối số kiểu ẩn {α : Type} vào chữ ký.
#check pushFront
-- END: ch04-old-1-solution

-- Kiểu đầu ở Type. Kiểu thứ hai lượng hóa qua cả Type nên ở Type 1.
-- BEGIN: ch04-old-2-solution
#check (Nat → Nat)
#check ((A : Type) → A → A)

universe u

def idAt {A : Type u} (x : A) : A := x
#check @idAt
-- END: ch04-old-2-solution

-- BEGIN: ch04-old-3-solution
example (p q : Prop) (h : p → q) (hp : p) : q := h hp

example (p q r : Prop) : (p → q) → (q → r) → p → r :=
  fun hpq hqr hp => hqr (hpq hp)
-- END: ch04-old-3-solution

-- Homework 1, 2.3/6.7–6.8. Nghịch lý Burali–Forti xét tập mọi
-- số thứ tự. Lượng hóa qua Type làm các kiểu hàm dưới lên Type 1.
-- changeBool của chương xét đẳng thức giữa hai kiểu theo lối cổ điển.
#check (Nat × Bool → Nat)
#check ((A B : Type) → A × B → A)
#check ({α : Type} → α → α)
#check Type u

-- Homework 1, khảo sát B. Kiểu mã này chỉ sinh một họ kiểu nhỏ.
-- Nó không cung cấp mã cho mọi kiểu hay tạo một vũ trụ tự chứa.
inductive Code where
  | nat | bool | string
  | arrow : Code → Code → Code
def interp : Code → Type
  | .nat => Nat
  | .bool => Bool
  | .string => String
  | .arrow a b => interp a → interp b
example : interp (.arrow .bool .nat) = (Bool → Nat) := rfl

namespace Homework2

-- 1.1–1.3
namespace Explicit
variable (A B : Type)
def swap (p : A × B) : B × A := (p.2, p.1)
def diagonal (a : A) : A × A := (a, a)
def prepend (a : A) (xs : List A) : List A := a :: xs
end Explicit

namespace Implicit
variable {A B : Type}
def swap (p : A × B) : B × A := (p.2, p.1)
def diagonal (a : A) : A × A := (a, a)
def prepend (a : A) (xs : List A) : List A := a :: xs
end Implicit

#check @Explicit.swap
#check @Implicit.swap
#eval Explicit.swap Nat Bool (3, true)
#eval Explicit.swap _ _ (3, true)
#eval Implicit.swap (3, true)
#eval Explicit.diagonal Bool true
#eval Implicit.diagonal true
#eval @Implicit.diagonal Nat 2
#eval Explicit.prepend Nat 3 [4, 5]
#eval Explicit.prepend _ 3 [4, 5]
#eval Implicit.prepend 3 [4, 5]
#eval @Implicit.prepend Nat 3 [4, 5]

-- 1.4. cst kiểm tra số có bằng 0; kết quả của mapPair là một cặp Boolean.
def mapPair {A B : Type} (f : A → B) (p : A × A) : B × B := (f p.1, f p.2)
def cst (n : Nat) : Bool := n == 0
#check mapPair cst
#eval mapPair cst (0, 5)

-- 1.5. Lean lấy A từ kiểu của xs, B từ chữ ký của pick và n từ
-- thân addN. five không dùng biến nào.
namespace Variables
variable (A B : Type) (n : Nat) (xs : List A)
def keep (x : A) : A := x
def pick (_ : B) (x : A) : A := x
def addN (m : Nat) : Nat := m + n
def len : Nat := xs.length
def five : Nat := 5
#check @keep
#check @pick
#check @addN
#check @len
#check @five
end Variables

namespace ExplicitParameters
def keep (A : Type) (x : A) : A := x
def pick (A B : Type) (_ : B) (x : A) : A := x
def addN (n m : Nat) : Nat := m + n
def len (A : Type) (xs : List A) : Nat := xs.length
def five : Nat := 5
end ExplicitParameters

section Rules
variable {A B C D : Prop} {Proof : Prop → Type}
variable (and_intro : ∀ {p q}, Proof p → Proof q → Proof (p ∧ q))
variable (and_elim_left : ∀ {p q}, Proof (p ∧ q) → Proof p)
variable (and_elim_right : ∀ {p q}, Proof (p ∧ q) → Proof q)
variable (imp_elim : ∀ {p q}, Proof (p → q) → Proof p → Proof q)
variable (imp_intro : ∀ {p q}, (Proof p → Proof q) → Proof (p → q))

-- 2.1–2.2. Các đích trong lần lượt là Proof B và Proof C ở (a),
-- Proof A ở (b), và Proof C ở (c).
def thm_a (hab : Proof (A → B)) (hac : Proof (A → C)) : Proof (A → (B ∧ C)) :=
  imp_intro (fun ha => and_intro (imp_elim hab ha) (imp_elim hac ha))
def thm_b : Proof (A → B → A) :=
  imp_intro (fun ha => imp_intro (fun _ => ha))
def thm_c (hab : Proof (A → B)) (hbc : Proof (B → C)) : Proof (A → C) :=
  imp_intro (fun ha => imp_elim hbc (imp_elim hab ha))

-- 2.3(a)–(c)
def fromRight (h : Proof ((A → B) → C)) : Proof (B → C) :=
  imp_intro (fun hb => imp_elim h (imp_intro (fun _ => hb)))
def splitImp (h : Proof (A → (B ∧ C))) : Proof ((A → B) ∧ (A → C)) :=
  and_intro (imp_intro (fun ha => and_elim_left (imp_elim h ha)))
    (imp_intro (fun ha => and_elim_right (imp_elim h ha)))
def mapAnd (hab : Proof (A → B)) (hcd : Proof (C → D)) :
    Proof ((A ∧ C) → (B ∧ D)) :=
  imp_intro (fun h => and_intro
    (imp_elim hab (and_elim_left h)) (imp_elim hcd (and_elim_right h)))

-- 2.4(a)–(e). Truyền các luật của bài dưới dạng giả thiết.
variable (or_intro_left : ∀ {p q}, Proof p → Proof (p ∨ q))
variable (or_intro_right : ∀ {p q}, Proof q → Proof (p ∨ q))
variable (or_elim : ∀ {p q r}, Proof (p ∨ q) → (Proof p → Proof r) →
  (Proof q → Proof r) → Proof r)
variable (false_elim : ∀ {p}, Proof False → Proof p)
variable (true_intro : Proof True)

-- 2.5(a)–(c)
def widen (h : Proof (A → B)) : Proof (A → (B ∨ C)) :=
  imp_intro (fun ha => or_intro_left (imp_elim h ha))
def fromFalseImp (h : Proof (A → False)) : Proof (A → B) :=
  imp_intro (fun ha => false_elim (imp_elim h ha))
def mapOrLeft (h : Proof (A ∨ B)) (hac : Proof (A → C)) : Proof (C ∨ B) :=
  or_elim h (fun ha => or_intro_left (imp_elim hac ha)) (fun hb => or_intro_right hb)

-- 2.6. Quy tắc đổi thứ tự các vế của phép hội suy được từ ba luật.
def andSwap (h : Proof (A ∧ B)) : Proof (B ∧ A) :=
  and_intro (and_elim_right h) (and_elim_left h)

-- 2.7(a)–(c). Từ True có thể suy False ∨ True. Luật sai
-- or_elim_left sẽ cho False rồi cho C bất kỳ. Luật or_elim
-- yêu cầu chứng minh cùng kết luận ở mỗi nhánh.
def everything (or_elim_left : ∀ {p q}, Proof (p ∨ q) → Proof p) : Proof C :=
  false_elim (or_elim_left (or_intro_right (p := False) true_intro))
end Rules

-- Khảo sát A. Sort 0 là Prop, Sort 1 là Type, Sort 2 là Type 1.
-- Với X : Sort u và Y x : Sort v, mức của (x : X) → Y x
-- là imax u v: bằng 0 nếu v = 0, còn lại là max u v.
#check Prop
#check Sort 0
#check Sort 1
#check Sort 2
#check True
#check True.intro
#check (Nat → Nat)
section Universes
variable (P Q : Prop) (A B : Type)
#check P → Q
#check A → B
#check A → Q
#check P → B
#check Prop → Prop
#check Prop → Type
#check Type → Prop
#check Type → Type
#check (A : Type) → A → A
#check (A : Type) → A → True
#check (P : Prop) → P → P
#check (P : Prop) → P → Nat
#check (P : Prop) → Nat
#check (T : Type 1) → T → True
-- Một chữ ký dùng được trong theorem nếu chính nó có kiểu Prop.
-- Lượng hóa qua Prop vẫn có thể cho một mệnh đề, trong khi Prop : Type.
end Universes

end Homework2

end Solutions.Ch04
