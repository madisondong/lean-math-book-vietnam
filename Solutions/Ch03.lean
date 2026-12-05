/-! Lời giải Chương 3. -/

namespace Solutions.Ch03

def mySnd (A B : Type) (pair : A × B) : B := pair.2
def mySndI {A B : Type} (pair : A × B) : B := pair.2

#eval mySnd Nat Bool (5, true)
#eval mySndI (5, true)

def twice {A : Type} (f : A → A) : A → A :=
  fun x => f (f x)

#eval twice (fun n : Nat => n + 5) 2
#eval twice Bool.not false

def Result : Bool → Type := fun b => if b then Nat else Bool

def defaultFor : (b : Bool) → Result b
  | true => (0 : Nat)
  | false => false

example : defaultFor true = (0 : Nat) := rfl
example : defaultFor false = false := rfl

end Solutions.Ch03
