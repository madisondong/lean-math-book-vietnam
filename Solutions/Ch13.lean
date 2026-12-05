namespace Solutions.Ch13

example (p q r : Prop) : (p ∧ q) → (q ∨ r) ∧ p := by
  intro h
  obtain ⟨hp, hq⟩ := h
  constructor
  · left
    exact hq
  · exact hp

example (f : Nat → Nat) (a b c : Nat) (h : f (a + (b + c)) = 10) :
    f (a + (c + b)) = 10 := by
  rw [Nat.add_comm c b]
  exact h

end Solutions.Ch13
