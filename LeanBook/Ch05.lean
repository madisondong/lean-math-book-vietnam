/-! Chương 5. Mệnh đề dưới dạng kiểu. -/

namespace LeanBook.Ch05

-- BEGIN: ch05-and
theorem my_theorem {p q : Prop} : p ∧ q → q ∧ p :=
  fun h => And.intro (And.right h) (And.left h)

def reorder {A B : Type} (pair : A × B) : B × A :=
  (pair.2, pair.1)
-- END: ch05-and

-- BEGIN: ch05-or
theorem or_commutes {p q : Prop} : p ∨ q → q ∨ p :=
  fun h => Or.elim h
    (fun hp => Or.inr hp)
    (fun hq => Or.inl hq)

theorem shared_result {p q r : Prop}
    (hp : p → r) (hq : q → r) : p ∨ q → r :=
  fun h => Or.elim h hp hq
-- END: ch05-or

-- BEGIN: ch05-counterexample
theorem and_or_assoc_counterexample :
    ¬ (True ∨ (False ∧ False) → (True ∨ False) ∧ False) :=
  fun h => (h (Or.inl True.intro)).right
-- END: ch05-counterexample

-- BEGIN: ch05-distribution
theorem or_distributes_over_and {p q r : Prop} :
    p ∨ (q ∧ r) → (p ∨ q) ∧ (p ∨ r) :=
  fun h => Or.elim h
    (fun hp => And.intro (Or.inl hp) (Or.inl hp))
    (fun hqr => And.intro (Or.inr hqr.left) (Or.inr hqr.right))
-- END: ch05-distribution

end LeanBook.Ch05
