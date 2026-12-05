/-! Lời giải Chương 5. -/

namespace Solutions.Ch05

example (p q r : Prop) : (p ∧ q) ∧ r → p ∧ (q ∧ r) :=
  fun h => And.intro h.left.left (And.intro h.left.right h.right)

example (p q r : Prop) : (p ∨ q) ∨ r → p ∨ (q ∨ r) :=
  fun h => Or.elim h
    (fun hpq => Or.elim hpq (fun hp => Or.inl hp) (fun hq => Or.inr (Or.inl hq)))
    (fun hr => Or.inr (Or.inr hr))

example (p q r : Prop) : (p ∨ q) → (p → r) → (q → r) → r :=
  fun hpq hp hq => Or.elim hpq hp hq

example (p q r : Prop) : (p ∨ q) ∧ (p ∨ r) → p ∨ (q ∧ r) :=
  fun h => Or.elim h.left
    (fun hp => Or.inl hp)
    (fun hq => Or.elim h.right
      (fun hp => Or.inl hp)
      (fun hr => Or.inr ⟨hq, hr⟩))

end Solutions.Ch05
