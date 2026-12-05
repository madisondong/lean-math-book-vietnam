/-! Lời giải Chương 7. -/

namespace Solutions.Ch07

example (A : Type) (P Q : A → Prop) :
    (∀ x : A, P x) ∧ (∀ x : A, Q x) → ∀ x : A, P x ∧ Q x :=
  fun h x => ⟨h.left x, h.right x⟩

example (A : Type) (P Q : A → Prop) :
    (∀ x : A, P x) ∨ (∀ x : A, Q x) → ∀ x : A, P x ∨ Q x :=
  fun h x => h.elim (fun hp => Or.inl (hp x)) (fun hq => Or.inr (hq x))

example (A B : Type) (R : A → B → Prop) :
    (∃ x : A, ∀ y : B, R x y) → ∀ y : B, ∃ x : A, R x y :=
  fun ⟨x, hx⟩ y => ⟨x, hx y⟩

example (A : Type) (P : A → Prop) :
    (¬ ∃ x : A, P x) ↔ (∀ x : A, ¬P x) :=
  Iff.intro
    (fun h x hx => h ⟨x, hx⟩)
    (fun h ⟨x, hx⟩ => h x hx)

example (A : Type) (P Q : A → Prop) :
    (∀ x : A, P x → Q x) → (∃ x : A, ¬Q x) → (∃ x : A, ¬P x) :=
  fun h ⟨x, hnq⟩ => ⟨x, fun hp => hnq (h x hp)⟩

-- 7.6. Phần bù của U là nửa mặt phẳng y ≤ 0. Các điểm trên
-- đường y = 0 có lân cận cắt cả y > 0, nên phần trong là y < 0.
-- Lấy phần trong của phần bù lần nữa thu lại U. Hợp U ∪ ¬U
-- thiếu mọi điểm trên đường y = 0.

-- 7.7. Xem hai bảng tập mở và lời giải trên giấy trong chương.

end Solutions.Ch07
