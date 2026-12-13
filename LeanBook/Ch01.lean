-- Chương 1. Làm quen với Lean

-- BEGIN: evaluate
#eval 2 + 1
#eval 1 + 3
-- END: evaluate

-- BEGIN: define
def x := 1 + 2
#eval x
-- END: define

-- BEGIN: types
#check 1 + 2
#check x
#check true
#check false
-- END: types

-- BEGIN: ch01-large-nat
#check 1
#check 198726349871632948761293874619287364918273649817243
-- END: ch01-large-nat

-- BEGIN: type-theory
#check Nat
#check Bool
#check (3 : Nat)
#check (3 : Int)
-- END: type-theory

-- BEGIN: ch01-subtraction
#eval (1 : Nat) - 2
#eval (1 : Int) - 2
-- END: ch01-subtraction

-- BEGIN: duplicate
/-- error: `x` has already been declared -/
#guard_msgs in
def x := 1 + 3
-- END: duplicate

-- BEGIN: namespace
namespace Example1

def x := 1 + 3
#eval x

end Example1

#eval x
#eval Example1.x
-- END: namespace

-- BEGIN: proof
example : x = 3 := rfl
-- END: proof
