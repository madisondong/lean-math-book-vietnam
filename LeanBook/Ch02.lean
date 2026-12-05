/-! Chương 2. Không gian tên, kiểu tích và hàm. -/

namespace LeanBook.Ch02

-- BEGIN: ch02-names
namespace Example
def x : Nat := 1
def y : Nat := 2
end Example

def Example.v : Nat := 17

section
open Example
#eval x + y
end

#eval Example.v
-- END: ch02-names

-- BEGIN: ch02-products
def q : Bool × String := (true, "hello")
def t : String × String × String := ("x", "y", "z")

#check Nat
#check String
#check Bool × String
#eval q.1
#eval q.snd
#eval t.2.1
-- END: ch02-products

-- BEGIN: ch02-functions
def f : Nat → Nat := fun x => x + 5
def mystery : Bool → Bool := fun x => x && false

#check f
#check Nat.add
#check Nat.succ
#eval f 3
#eval mystery true

def positive : Nat → Bool := fun n => decide (n > 0)
def positiveProp : Nat → Prop := fun n => n > 0

#check positiveProp
#eval positive 0
-- END: ch02-functions

-- BEGIN: ch02-currying
def mult (x y : Nat) : Nat := x * y
def mult' : Nat × Nat → Nat := fun (x, y) => mult x y

def triple : Nat → Nat := mult 3
def sixMore : Nat → Nat := fun n => n + 6
def tripleAfterAdd : Nat → Nat := triple ∘ sixMore

#check mult
#check mult 3
#check mult'
#eval mult' (3, 4)
#eval tripleAfterAdd 4
-- END: ch02-currying

end LeanBook.Ch02
