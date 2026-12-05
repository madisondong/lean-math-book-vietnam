import LeanBook.Ch25

namespace Solutions.Ch25

-- BEGIN: ch25-ex-1-solution
theorem exists_nat_larger_than_both (a b : Nat) :
    ∃ m : Nat, a < m ∧ b < m := by
  obtain ⟨m, hm⟩ := LeanBook.Ch25.propietat_arquimediana (max a b)
  exact ⟨m, Nat.lt_of_le_of_lt (Nat.le_max_left a b) hm,
    Nat.lt_of_le_of_lt (Nat.le_max_right a b) hm⟩

#print axioms exists_nat_larger_than_both
-- END: ch25-ex-1-solution

end Solutions.Ch25
