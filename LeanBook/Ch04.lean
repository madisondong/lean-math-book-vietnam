/-! Chương 4. Vũ trụ kiểu và phán đoán logic. -/

namespace LeanBook.Ch04

-- BEGIN: ch04-variables
set_option autoImplicit false

section
variable {α β : Type}

def first (p : α × β) : α := p.1
def makepair (a : α) (b : β) : α × β := (a, b)
def identity (x : α) : α := x
end

#check first
#check identity
#eval first (makepair true 4)
/-- error: Unknown identifier -/
#guard_msgs (substring := true) in
#check α
-- END: ch04-variables

-- BEGIN: ch04-universes
universe u

def identityU {α : Type u} (x : α) : α := x

#check Nat
#check Type
#check Type 1
#check ((α : Type) → α → α)
#check (Nat → Nat)
#check identityU
-- END: ch04-universes

-- BEGIN: ch04-axiom-model
namespace LogicModel
axiom Proof : Prop → Type
axiom and_intro {p q : Prop} : Proof p → Proof q → Proof (p ∧ q)
axiom and_elim_left {p q : Prop} : Proof (p ∧ q) → Proof p
axiom and_elim_right {p q : Prop} : Proof (p ∧ q) → Proof q
axiom imp_intro {p q : Prop} : (Proof p → Proof q) → Proof (p → q)
axiom imp_elim {p q : Prop} : Proof (p → q) → Proof p → Proof q

noncomputable def my_theorem (p q : Prop) : Proof (p ∧ q → q ∧ p) :=
  imp_intro (fun h => and_intro (and_elim_right h) (and_elim_left h))
end LogicModel
-- END: ch04-axiom-model

-- BEGIN: ch04-native
theorem and_swap (p q : Prop) : p ∧ q → q ∧ p :=
  fun h => And.intro (And.right h) (And.left h)

#print axioms LogicModel.my_theorem
#print axioms and_swap
-- END: ch04-native

-- BEGIN: ch04-goal
example (p q : Prop) : p ∧ q → q ∧ p := by
  intro h
  trace_state
  exact And.intro h.right h.left
-- END: ch04-goal

-- BEGIN: ch04-classical-family
noncomputable def changeBool {α : Type} (x : α) : α := by
  classical
  exact if h : α = Bool then cast h.symm (!(cast h x)) else x

example : changeBool true = false := by
  simp [changeBool]
-- END: ch04-classical-family

end LeanBook.Ch04
