/-! Chương 6. Phủ định, tương đương và logic cổ điển. -/

namespace LeanBook.Ch06

-- BEGIN: ch06-structure
theorem linear_distributivity {p q r : Prop} :
    (p ∨ q) ∧ r → p ∨ (q ∧ r) :=
  fun h =>
    have hr : r := h.right
    show p ∨ (q ∧ r) from
      h.left.elim (fun hp => Or.inl hp) (fun hq => Or.inr ⟨hq, hr⟩)

theorem linear_distributivity' {p q r : Prop} :
    (p ∨ q) ∧ r → p ∨ (q ∧ r) :=
  fun h => Or.elim h.left
    (fun hp => Or.inl hp) (fun hq => Or.inr (And.intro hq h.right))
-- END: ch06-structure

-- BEGIN: ch06-negation
example (p : Prop) : (¬p) = (p → False) := rfl

example (p : Prop) : p → True := fun _ => True.intro
example (p : Prop) : p → True := fun _ => trivial
example (p : Prop) : False → p := fun h => False.elim h

theorem not_not_introduction {p : Prop} : p → ¬¬p :=
  fun hp hnp => hnp hp

theorem not_and_not {p : Prop} : ¬ (p ∧ ¬p) :=
  fun h => h.right h.left

theorem contrapositive {p q : Prop} (h : p → q) : ¬q → ¬p :=
  fun hnq hp => absurd (h hp) hnq
-- END: ch06-negation

-- BEGIN: ch06-iff
theorem and_comm_iff (p q : Prop) : p ∧ q ↔ q ∧ p :=
  Iff.intro
    (fun h => ⟨h.right, h.left⟩)
    (fun h => ⟨h.right, h.left⟩)
-- END: ch06-iff

-- BEGIN: ch06-dne
theorem dne {p : Prop} : ¬¬p → p :=
  fun h => (Classical.em p).elim (fun hp => hp) (fun hnp => False.elim (h hnp))

example {p : Prop} : ¬¬p → p := Classical.byContradiction
-- END: ch06-dne

-- BEGIN: ch06-classical
theorem not_and_of_or_not {p q : Prop} : ¬p ∨ ¬q → ¬ (p ∧ q) :=
  fun h hpq => h.elim (fun hnp => hnp hpq.left) (fun hnq => hnq hpq.right)

theorem or_not_of_not_and {p q : Prop} : ¬ (p ∧ q) → ¬p ∨ ¬q :=
  fun h => (Classical.em p).elim
    (fun hp => Or.inr (fun hq => h ⟨hp, hq⟩))
    (fun hnp => Or.inl hnp)

#print axioms not_and_of_or_not
#print axioms or_not_of_not_and
-- END: ch06-classical

-- BEGIN: ch06-counterexample
example : ¬ (¬ (True ∧ False) ↔ (¬True ∧ ¬False)) :=
  fun h =>
    have hn : ¬ (True ∧ False) := fun hpq => hpq.right
    (h.mp hn).left True.intro
-- END: ch06-counterexample

-- BEGIN: ch06-irrelevance
theorem and_to_or_left {p q : Prop} : p ∧ q → p ∨ q :=
  fun h => Or.inl h.left

theorem and_to_or_right {p q : Prop} : p ∧ q → p ∨ q :=
  fun h => Or.inr h.right

example {p q : Prop} : (@and_to_or_left p q) = (@and_to_or_right p q) := rfl
-- END: ch06-irrelevance

end LeanBook.Ch06
