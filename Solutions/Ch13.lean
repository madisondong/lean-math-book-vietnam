namespace Solutions.Ch13

-- BEGIN: ch13-old-1-solution
example (p q r : Prop) : (p ∧ q) → (q ∨ r) ∧ p := by
  intro h
  obtain ⟨hp, hq⟩ := h
  constructor
  · left
    exact hq
  · exact hp
-- END: ch13-old-1-solution

-- BEGIN: ch13-old-2-solution
example (f : Nat → Nat) (a b c : Nat) (h : f (a + (b + c)) = 10) :
    f ((b + c) + a) = 10 := by
  rw [Nat.add_comm] at h
  exact h

example (f : Nat → Nat) (a b c : Nat) (h : f (a + (b + c)) = 10) :
    f (a + (c + b)) = 10 := by
  rw [Nat.add_comm b c] at h
  exact h
-- END: ch13-old-2-solution

-- BEGIN: ch13-old-3-solution
-- Homework 2, câu 3.2. Các luật dựng và tách phép hội bằng tactic.
theorem and_intro (A B : Prop) : A → B → A ∧ B := by
  intro hA hB
  exact ⟨hA, hB⟩

theorem and_elim_left (A B : Prop) : A ∧ B → A := by
  intro h
  obtain ⟨hA, _⟩ := h
  exact hA

theorem and_elim_right (A B : Prop) : A ∧ B → B := by
  intro h
  obtain ⟨_, hB⟩ := h
  exact hB

#check and_intro
-- END: ch13-old-3-solution

end Solutions.Ch13
