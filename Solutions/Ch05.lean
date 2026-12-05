import LeanBook.Ch05

/-! Lời giải Chương 5. -/

namespace Solutions.Ch05

-- BEGIN: ch05-old-1-solution
example (p q r : Prop) : (p ∧ q) ∧ r → p ∧ (q ∧ r) :=
  fun h =>
    let hpq := And.left h
    And.intro (And.left hpq) (And.intro (And.right hpq) (And.right h))
-- END: ch05-old-1-solution

-- BEGIN: ch05-old-2-solution
example (p q r : Prop) : (p ∨ q) ∨ r → p ∨ (q ∨ r) :=
  fun h => Or.elim h
    (fun hpq => Or.elim hpq (fun hp => Or.inl hp) (fun hq => Or.inr (Or.inl hq)))
    (fun hr => Or.inr (Or.inr hr))

example (p q r : Prop) : (p ∨ q) → (p → r) → (q → r) → r :=
  fun hpq hp hq => Or.elim hpq hp hq
-- END: ch05-old-2-solution

-- BEGIN: ch05-old-3-solution
example (p q r : Prop) : (p ∨ q) ∧ (p ∨ r) → p ∨ (q ∧ r) :=
  fun h => Or.elim h.left
    (fun hp => Or.inl hp)
    (fun hq => Or.elim h.right
      (fun hp => Or.inl hp)
      (fun hr => Or.inr ⟨hq, hr⟩))
-- END: ch05-old-3-solution

namespace Homework2
variable {A B C : Prop}

-- 3.1–3.3. Các chữ ký lần lượt ghép, tách trái và tách phải.
-- Hàm nhận chứng minh trực tiếp là chứng minh của phép kéo theo.
#check @And.intro
#check @And.left
#check @And.right
theorem and_intro : A → B → A ∧ B := fun a b => ⟨a, b⟩
theorem and_elim_left : A ∧ B → A := fun h => h.left
theorem and_elim_right : A ∧ B → B := fun h => h.right
theorem imp_elim : (A → B) → A → B := fun h a => h a
theorem imp_intro : (A → B) → A → B := fun h => h
#check @and_intro

-- 3.4(a)–(e)
theorem or_intro_left : A → A ∨ B := Or.inl
theorem or_intro_right : B → A ∨ B := Or.inr
theorem or_elim : A ∨ B → (A → C) → (B → C) → C := Or.elim
theorem false_elim : False → A := False.elim
theorem true_intro : True := True.intro

-- 3.5
theorem thm1 (h : A → B) : A → B ∨ C := fun a => Or.inl (h a)
theorem thm2 (h : A → False) : A → B := fun a => False.elim (h a)
theorem thm3 (h1 : A ∨ B) (h2 : A → C) : C ∨ B :=
  h1.elim (fun a => Or.inl (h2 a)) (fun b => Or.inr b)

-- 3.6. theorem yêu cầu chữ ký thuộc Prop. def với một chứng minh
-- hợp lệ về mặt kiểu nhưng linter khuyên dùng theorem.
def five : Nat := 5
/-- error: type of theorem -/
#guard_msgs (substring := true) in
theorem five' : Nat := 5
set_option linter.defProp false in
def pf : True := True.intro
theorem pf' : True := True.intro
#check True ∧ False
#check Nat
#check Nat → Nat

-- 3.7. Định nghĩa lấy cả biến xuất hiện trong thân. Định lý
-- chỉ tự đưa vào biến cần đặt trong phát biểu; cho hyp_A hiện rõ.
section VariablesInTheorems
variable (P : Prop) (hyp_A : P)
set_option linter.defProp false in
def usesHyp : P := hyp_A
#check @usesHyp
/-- error: Unknown identifier -/
#guard_msgs (substring := true) in
theorem usesHypRejected : P := hyp_A
theorem usesHyp' (h : P) : P := h
end VariablesInTheorems

-- Khảo sát C. Với phép hội, cặp mang hai chứng minh. Cùng
-- cách tổ chức đối số dùng được cho các mệnh đề dưới đây.
theorem curry : (A ∧ B → C) → A → B → C := fun h a b => h ⟨a, b⟩
theorem uncurry : (A → B → C) → A ∧ B → C := fun h p => h p.left p.right
theorem swapPair : A ∧ B ↔ B ∧ A :=
  ⟨fun p => ⟨p.right, p.left⟩, fun p => ⟨p.right, p.left⟩⟩
theorem reassoc : (A ∧ B) ∧ C ↔ A ∧ (B ∧ C) :=
  ⟨fun p => ⟨p.left.left, p.left.right, p.right⟩,
   fun p => ⟨⟨p.left, p.right.left⟩, p.right.right⟩⟩
theorem double_and : A ∧ A ↔ A := ⟨And.left, fun a => ⟨a, a⟩⟩
def duplicateBool (a : Bool) : Bool × Bool := (a, a)
#eval duplicateBool (false, true).1
#eval (duplicateBool true).1
-- Vòng đi-về trên Bool là đồng nhất. Trên tích, nó biến
-- (false, true) thành (false, false). Với mệnh đề, ↔ chỉ yêu cầu
-- một chứng minh mỗi chiều, nên hai ánh xạ dữ liệu không cần ngược nhau.

end Homework2

-- BEGIN: ch05-compact-sum-tags
open LeanBook.Ch05 (characteristic_function_of_second_summand)

def characteristic_function_of_first_summand {X Y : Type} : X ⊕ Y → Bool
  | .inl _ => true
  | .inr _ => false

def rightSample : Nat ⊕ List String := .inr ["Lean"]

#eval (characteristic_function_of_first_summand rightSample,
  characteristic_function_of_second_summand rightSample)
-- END: ch05-compact-sum-tags

end Solutions.Ch05
