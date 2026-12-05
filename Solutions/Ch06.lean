/-! Lời giải Chương 6. -/

namespace Solutions.Ch06

example (p q : Prop) : p ∧ (p ∨ q) ↔ p :=
  Iff.intro (fun h => h.left) (fun hp => ⟨hp, Or.inl hp⟩)

example (p : Prop) : ¬¬¬p ↔ ¬p :=
  Iff.intro
    (fun h hp => h (fun hnp => hnp hp))
    (fun hnp hnnp => hnnp hnp)

example (p q : Prop) : ¬ (p ∨ q) ↔ ¬p ∧ ¬q :=
  Iff.intro
    (fun h => ⟨fun hp => h (Or.inl hp), fun hq => h (Or.inr hq)⟩)
    (fun h hpq => Or.elim hpq h.left h.right)

theorem de_morgan_and (p q : Prop) : ¬ (p ∧ q) → ¬p ∨ ¬q :=
  fun h => (Classical.em q).elim
    (fun hq => Or.inl (fun hp => h ⟨hp, hq⟩))
    (fun hnq => Or.inr hnq)

#print axioms de_morgan_and

end Solutions.Ch06
