namespace LeanBook.Ch13

-- BEGIN: ch13-and-swap
theorem and_swap1 (p q : Prop) : p ∧ q → q ∧ p :=
  fun h => ⟨h.2, h.1⟩

theorem and_swap2 (p q : Prop) : p ∧ q → q ∧ p := by
  intro h
  trace_state
  obtain ⟨hp, hq⟩ := h
  trace_state
  constructor
  · trace_state
    exact hq
  · exact hp
-- END: ch13-and-swap

-- BEGIN: ch13-proof-term
set_option pp.proofs true in
#print and_swap2
-- END: ch13-proof-term

-- BEGIN: ch13-basic-tactics
example (p q : Prop) : p → q → p := by
  intros hp _
  assumption

theorem example2 (p q r : Prop) (hpq : p → q) (hqr : q → r) (hp : p) : r := by
  apply hqr
  exact hpq hp

example (n m : Nat) : n + m = m + n := by
  apply?
-- END: ch13-basic-tactics

-- BEGIN: ch13-or-and-rewrite
example (p q : Prop) (h : p ∨ q) : q ∨ p := by
  rcases h with hp | hq
  · right
    exact hp
  · left
    exact hq

example (a b c : Nat) (h1 : a = b) (h2 : c = b) : a = c := by
  rw [h1, h2]

example (a b c : Nat) (h : a + b = c) : c = a + b := by
  rw [← h]

example : 2 + 2 = 4 := by rfl
-- END: ch13-or-and-rewrite

end LeanBook.Ch13
