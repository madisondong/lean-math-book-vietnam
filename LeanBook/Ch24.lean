import LeanBook.Ch23

namespace LeanBook.Ch24

open Ch23

-- BEGIN: ch24-checker
def below (n : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, m => if m < n then true else below n fuel (step m)

def checkFrom (fuel : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | count + 1, n => below n fuel n && checkFrom fuel count (n + 1)

def checkFast (fuel N : Nat) : Bool := checkFrom fuel (N - 1) 2
-- END: ch24-checker

-- BEGIN: ch24-descent-27
example : below 27 96 27 = false := by decide
example : below 27 97 27 = true := by decide

example : below 2 1 0 = true := rfl
example : ¬ Collatz 0 := fun h ↦ Nat.not_lt_zero 0 h.pos
-- END: ch24-descent-27

-- BEGIN: ch24-below
theorem below_sound (n : Nat) (hsmall : ∀ m, 0 < m → m < n → Collatz m)
    (fuel m : Nat) (hm : 0 < m) (h : below n fuel m = true) : Collatz m := by
  induction fuel generalizing m with
  | zero => simp [below] at h
  | succ fuel ih =>
      by_cases hlt : m < n
      · exact hsmall m hm hlt
      · have hstep : below n fuel (step m) = true := by
          simpa [below, hlt] using h
        exact step_sound (ih (step m) (step_pos hm) hstep)
-- END: ch24-below

-- BEGIN: ch24-invariant
theorem checkFrom_sound (fuel count n : Nat)
    (hsmall : ∀ j, 0 < j → j < n → Collatz j) (hn : 0 < n)
    (h : checkFrom fuel count n = true) :
    ∀ j, 0 < j → j < n + count → Collatz j := by
  induction count generalizing n with
  | zero => simpa using hsmall
  | succ count ih =>
      have both : below n fuel n = true ∧ checkFrom fuel count (n + 1) = true := by
        simpa only [checkFrom, Bool.and_eq_true] using h
      have current : Collatz n := below_sound n hsmall fuel n hn both.1
      have extended : ∀ j, 0 < j → j < n + 1 → Collatz j := by
        intro j hj hjn
        by_cases he : j = n
        · exact he.symm ▸ current
        · exact hsmall j hj (by omega)
      intro j hj hjn
      exact ih (n + 1) extended (by omega) both.2 j hj (by omega)
-- END: ch24-invariant

-- BEGIN: ch24-final
theorem checkFast_sound (fuel N : Nat) (h : checkFast fuel N = true) :
    CollatzUpTo N := by
  have base : ∀ j, 0 < j → j < 2 → Collatz j := by
    intro j hj hjlt
    have he : j = 1 := by omega
    exact he.symm ▸ Collatz.one
  intro n hn hnN
  exact checkFrom_sound fuel (N - 1) 2 base (by omega) h n hn (by omega)

theorem fast_upto_15 : CollatzUpTo 15 :=
  checkFast_sound 30 15 (by decide +kernel)

#eval checkFast 30 15
#print axioms fast_upto_15
-- END: ch24-final

end LeanBook.Ch24
