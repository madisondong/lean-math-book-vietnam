/-! Chương 3. Đa hình, đối số ẩn và kiểu hàm phụ thuộc. -/

namespace LeanBook.Ch03

-- BEGIN: ch03-explicit
namespace Polymorphic
def first (A B : Type) (pair : A × B) : A := pair.1

#check first
#eval first Nat Bool (1, true)
#eval first _ _ ("Hi", 17)
end Polymorphic
-- END: ch03-explicit

-- BEGIN: ch03-implicit
namespace Implicit
def first {A B : Type} (pair : A × B) : A := pair.1

set_option pp.explicit true in
#check Prod.fst

#print first
#eval first (true, 8)
#eval @first Int Bool (1, true)
end Implicit
-- END: ch03-implicit

-- BEGIN: ch03-lists
def doubleton {A : Type} (x y : A) : List A := [x, y]

#print List.nil
#check ([] : List Nat)
#eval doubleton true false
#eval List.length (doubleton "Hà Nội" "Huế")
#eval (List.cons 3 ([] : List Nat)).length
-- END: ch03-lists

-- BEGIN: ch03-dependent
def T : Bool → Type := fun x => if x then Nat else String

def a : T true := (5 : Nat)
def b : T false := "hi"

-- END: ch03-dependent

-- BEGIN: ch03-if-failure
/-- error: Application type mismatch -/
#guard_msgs (substring := true) in
def f : (x : Bool) → T x :=
  fun x => if x then (5 : Nat) else ("Hi" : String)
-- END: ch03-if-failure

-- BEGIN: ch03-match
def f_fixed : (x : Bool) → T x
  | true => (5 : Nat)
  | false => "Hi"

example : f_fixed true = (5 : Nat) := rfl
example : f_fixed false = "Hi" := rfl
-- END: ch03-match

end LeanBook.Ch03
