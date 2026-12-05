namespace LeanBook.Ch11

-- BEGIN: ch11-false-exists
namespace Logic

inductive False : Prop

theorem False.elim {q : Prop} (h : False) : q := nomatch h

inductive Exists {α : Type} (P : α → Prop) : Prop where
  | intro (x : α) : P x → Exists P

theorem Exists.elim {α : Type} {P : α → Prop} {q : Prop}
    (h : Exists P) (next : ∀ x, P x → q) : q :=
  match h with
  | .intro x hx => next x hx

end Logic
-- END: ch11-false-exists

-- BEGIN: ch11-point
structure Point where
  x : Nat := 0
  y : Nat := 0

def point : Point where
  x := 2
  y := 3

def liftY (p : Point) : Point := { p with y := p.y + 1 }

def sumFields (p : Point) : Nat :=
  let ⟨x, y⟩ := p
  x + y

theorem liftY_x (p : Point) : (liftY p).x = p.x := rfl
-- END: ch11-point

-- BEGIN: ch11-bundled-group
namespace Bundled

structure Group where
  carrier : Type
  mul : carrier → carrier → carrier
  one : carrier
  inv : carrier → carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  inv_mul : ∀ a, mul (inv a) a = one

def intGroup : Group where
  carrier := Int
  mul := Int.add
  one := 0
  inv := Int.neg
  mul_assoc := Int.add_assoc
  one_mul := Int.zero_add
  inv_mul := Int.add_left_neg
-- END: ch11-bundled-group

-- BEGIN: ch11-cancel
theorem undo_left (G : Group) (a b : G.carrier) :
    G.mul (G.inv a) (G.mul a b) = b :=
  calc
    G.mul (G.inv a) (G.mul a b)
        = G.mul (G.mul (G.inv a) a) b := (G.mul_assoc (G.inv a) a b).symm
    _ = G.mul G.one b := congrArg (fun x => G.mul x b) (G.inv_mul a)
    _ = b := G.one_mul b

theorem left_cancel (G : Group) (a b c : G.carrier)
    (h : G.mul a b = G.mul a c) : b = c :=
  calc
    b = G.mul (G.inv a) (G.mul a b) := (undo_left G a b).symm
    _ = G.mul (G.inv a) (G.mul a c) := congrArg (G.mul (G.inv a)) h
    _ = c := undo_left G a c
-- END: ch11-cancel

end Bundled
end LeanBook.Ch11
