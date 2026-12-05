/-! Lời giải Chương 6. -/

namespace Solutions.Ch06

-- BEGIN: ch06-old-1-solution
example (p q : Prop) : p ∧ (p ∨ q) ↔ p :=
  Iff.intro (fun h => h.left) (fun hp => ⟨hp, Or.inl hp⟩)
-- END: ch06-old-1-solution

-- BEGIN: ch06-old-2-solution
example (p : Prop) : ¬¬¬p ↔ ¬p :=
  Iff.intro
    (fun h hp => h (fun hnp => hnp hp))
    (fun hnp hnnp => hnnp hnp)
-- END: ch06-old-2-solution

-- BEGIN: ch06-old-3-solution
example (p q : Prop) : ¬ (p ∨ q) ↔ ¬p ∧ ¬q :=
  Iff.intro
    (fun h => ⟨fun hp => h (Or.inl hp), fun hq => h (Or.inr hq)⟩)
    (fun h hpq => Or.elim hpq h.left h.right)
-- END: ch06-old-3-solution

-- BEGIN: ch06-old-4-solution
theorem de_morgan_and (p q : Prop) : ¬ (p ∧ q) → ¬p ∨ ¬q :=
  fun h => (Classical.em q).elim
    (fun hq => Or.inl (fun hp => h ⟨hp, hq⟩))
    (fun hnq => Or.inr hnq)

#print axioms de_morgan_and
-- END: ch06-old-4-solution

namespace Homework3
variable {p q r : Prop}

-- 1.1–1.2
theorem andDistributes : p ∧ (q ∨ r) → (p ∧ q) ∨ (p ∧ r) :=
  fun h => h.right.elim
    (fun hq => Or.inl ⟨h.left, hq⟩) (fun hr => Or.inr ⟨h.left, hr⟩)
theorem orDistributes : p ∨ (q ∧ r) → (p ∨ q) ∧ (p ∨ r) :=
  fun h => h.elim
    (fun hp => ⟨Or.inl hp, Or.inl hp⟩) (fun hqr => ⟨Or.inr hqr.left, Or.inr hqr.right⟩)

-- 1.3–1.4
theorem noBoth : ¬ (p ∧ ¬p) := fun h => h.right h.left
theorem selfContra : (p → ¬p) → ¬p := fun h hp => h hp hp

-- 1.5–1.6
theorem absorbAnd : p ∧ (p ∨ q) ↔ p :=
  ⟨fun h => h.left, fun hp => ⟨hp, Or.inl hp⟩⟩
theorem absorbOr : p ∨ (p ∧ q) ↔ p :=
  ⟨fun h => h.elim (fun hp => hp) (fun hpq => hpq.left), Or.inl⟩

-- 1.7–1.8
theorem demorganBack : ¬p ∨ ¬q → ¬ (p ∧ q) :=
  fun h hpq => h.elim (fun hnp => hnp hpq.left) (fun hnq => hnq hpq.right)
example : ¬ (¬ (True ∧ False) ↔ (¬True ∧ ¬False)) :=
  fun h => (h.mp (fun hpq => hpq.right)).left True.intro

-- 1.9–1.10
theorem iff_chain : (p ↔ q) → (q ↔ r) → (p ↔ r) :=
  fun hpq hqr => ⟨fun hp => hqr.mp (hpq.mp hp), fun hr => hpq.mpr (hqr.mpr hr)⟩
theorem tripleNegation : ¬¬¬p ↔ ¬p :=
  ⟨fun h hp => h (fun hn => hn hp), fun hn hnn => hnn hn⟩

-- 3.1–3.5. Dùng cấu trúc cú pháp yêu cầu cho từng chứng minh.
example : p ∧ (q ∨ r) → (p ∧ q) ∨ (p ∧ r) :=
  fun h =>
    have hp : p := h.left
    h.right.elim (fun hq => Or.inl ⟨hp, hq⟩) (fun hr => Or.inr ⟨hp, hr⟩)
example : p ∨ (q ∧ r) → (p ∨ q) ∧ (p ∨ r) :=
  fun h => h.elim
    (fun hp => ⟨Or.inl hp, Or.inl hp⟩)
    (fun hqr => ⟨Or.inr hqr.left, Or.inr hqr.right⟩)
example : (p → ¬p) → ¬p :=
  fun h hp => absurd hp (h hp)
example : p ∨ (p ∧ q) ↔ p :=
  ⟨fun h => h.elim (fun hp => hp) (fun hpq => hpq.left), Or.inl⟩
example : (p ↔ q) → (q ↔ r) → (p ↔ r) :=
  fun h₁ h₂ => show p ↔ r from
    ⟨fun hp => h₂.mp (h₁.mp hp), fun hr => h₁.mpr (h₂.mpr hr)⟩

-- 4. Bản tổng quát thay vế không được chọn bằng mệnh đề r.
theorem and_to_or_left : p ∧ q → p ∨ q := fun h => Or.inl h.left
theorem and_to_or_right : p ∧ q → p ∨ q := fun h => Or.inr h.right
theorem and_to_or_left' : p ∧ q → p ∨ r := fun h => Or.inl h.left
theorem and_to_or_right' : p ∧ q → r ∨ q := fun h => Or.inr h.right
theorem proof_irrelevance (h1 h2 : p) : h1 = h2 := rfl
theorem and_to_or_proofs_equal : (@and_to_or_left p q) = (@and_to_or_right p q) := rfl
-- Dấu @ cho phép chọn rõ cùng p, q ở hai vế của đẳng thức.

-- 5. Nếu h phủ định phép tuyển, từ h suy ra ¬p bằng cách
-- đưa p vào vế trái. Đưa ¬p vào vế phải lại mâu thuẫn với h.
theorem not_not_em : ¬¬ (p ∨ ¬p) :=
  fun h => h (Or.inr (fun hp => h (Or.inl hp)))
theorem dne : ¬¬p → p := fun h => Classical.byContradiction h
theorem em : p ∨ ¬p := dne not_not_em
#print axioms not_not_em
#print axioms em

-- 6.1–6.3. Nếu p ∧ q dẫn tới mâu thuẫn, xét p. Khi p đúng,
-- mỗi chứng minh của q dẫn tới mâu thuẫn, nên ¬q. Khi ¬p, chọn vế trái.
theorem demorganAnd : ¬ (p ∧ q) → ¬p ∨ ¬q :=
  fun h => (em (p := p)).elim
    (fun hp => Or.inr (fun hq => h ⟨hp, hq⟩))
    (fun hnp => Or.inl hnp)
#print axioms demorganAnd
-- Chứng minh có thể dựa vào nguyên lý cổ điển. Một thủ tục quyết định
-- chạy được vẫn cần cách tính; bài trung không tự cung cấp thủ tục đó.

-- Homework 2, khảo sát B. Đảo chiều phản đảo nhờ khử phủ định kép.
theorem from_contrapositive (h : ¬q → ¬p) : p → q :=
  fun hp => dne (fun hnq => h hnq hp)

namespace InvestigationA
-- Tách một chứng minh của Or chỉ được phép ở đây để tạo mệnh đề.
-- Giá trị kiểu Bool là dữ liệu. Nonempty đặt yêu cầu tồn tại
-- trong Prop; Classical.choice chọn dữ liệu ngoài phần thực thi.
/-- error: Tactic -/
#guard_msgs (substring := true) in
def decider0 (p : Prop) : Bool :=
  match Classical.em p with
  | Or.inl _ => true
  | Or.inr _ => false

#check Nonempty
#check @Nonempty.intro
#check @Classical.choice
example : Nonempty Bool := ⟨false⟩
example : Nonempty True := ⟨True.intro⟩
theorem nonempty_em (p : Prop) : Nonempty (p ∨ ¬p) := ⟨Classical.em p⟩

def prop_of_bool (b : Bool) : Prop := b = true
theorem my_nonempty (p : Prop) : Nonempty {b : Bool // prop_of_bool b ↔ p} :=
  (Classical.em p).elim
    (fun hp => ⟨⟨true, ⟨fun _ => hp, fun _ => rfl⟩⟩⟩)
    (fun hnp => ⟨⟨false,
      ⟨fun hf => False.elim (Bool.noConfusion hf), fun hp => False.elim (hnp hp)⟩⟩⟩)

noncomputable def decider_with_evidence (p : Prop) : {b : Bool // prop_of_bool b ↔ p} :=
  Classical.choice (my_nonempty p)
noncomputable def decider (p : Prop) : Bool := (decider_with_evidence p).1
theorem decider_works (p : Prop) : prop_of_bool (decider p) ↔ p :=
  (decider_with_evidence p).2
-- decider tạo dữ liệu nên đánh dấu noncomputable. decider_works
-- chỉ tạo chứng minh, không cần sinh mã thực thi.
end InvestigationA

namespace InvestigationB
def EM : Prop := ∀ p : Prop, p ∨ ¬p
def DNE : Prop := ∀ p : Prop, ¬¬p → p
def Peirce : Prop := ∀ p q : Prop, ((p → q) → p) → p

-- Các chứng minh tương đương này chỉ dùng giả thiết ở từng chiều.
theorem peirce_iff_dne : Peirce ↔ DNE :=
  ⟨fun h p hn => h p False (fun hpFalse => False.elim (hn hpFalse)),
   fun h p _q hr => h p (fun hn => hn (hr (fun hp => False.elim (hn hp))))⟩
theorem dne_iff_em : DNE ↔ EM :=
  ⟨fun h p => h (p ∨ ¬p) not_not_em,
   fun h p hn => (h p).elim (fun hp => hp) (fun hnp => False.elim (hn hnp))⟩

-- Với p, q cố định, ba chiều sau vẫn đúng.
example : (¬¬p → p) → (((p → q) → p) → p) :=
  fun hd hr => hd (fun hn => hn (hr (fun hp => False.elim (hn hp))))
example : (p ∨ ¬p) → (¬¬p → p) :=
  fun he hn => he.elim (fun hp => hp) (fun hnp => False.elim (hn hnp))
example : (p ∨ ¬p) → (((p → q) → p) → p) :=
  fun he hf => he.elim (fun hp => hp) (fun hn => hf (fun hp => False.elim (hn hp)))
-- Peirce cố định với q = p đúng vì có hàm đồng nhất p → p.
-- Chọn p là tập mở thủng một điểm để khử phủ định kép thất bại,
-- hoặc p là đĩa mở để bài trung thất bại (mô hình Chương 7).
-- Đĩa mở bằng phần trong của bao đóng của nó, nên thỏa DNE
-- tại p cố định. Đường biên vẫn làm EM thất bại. Do đó DNE
-- cố định không suy ra EM cố định.
end InvestigationB

end Homework3

end Solutions.Ch06
