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

-- BEGIN: ch11-dependent-pairs
def BoolList (n : Nat) : Type := { l : List Bool // l.length = n }

example : Σ n : Nat, BoolList n := ⟨2, ⟨[true, false], rfl⟩⟩
-- END: ch11-dependent-pairs

-- BEGIN: ch11-sigma-projection
def pr₂.{u, v} {A : Type u} {B : A → Type v} (p : Sigma B) : B p.1 :=
  p.2

example (p : Sigma BoolList) : p.2.1.length = p.1 :=
  (pr₂ p).2
-- END: ch11-sigma-projection

-- BEGIN: ch11-psigma-subtype
def toPSigma {A : Type} {P : A → Prop} : { x : A // P x } → Σ' x : A, P x
  | ⟨x, hx⟩ => ⟨x, hx⟩

def ofPSigma {A : Type} {P : A → Prop} : (Σ' x : A, P x) → { x : A // P x }
  | ⟨x, hx⟩ => ⟨x, hx⟩

example {A : Type} {P : A → Prop} (u : { x : A // P x }) : ofPSigma (toPSigma u) = u :=
  match u with
  | ⟨_, _⟩ => rfl

example {A : Type} {P : A → Prop} (u : Σ' x : A, P x) : toPSigma (ofPSigma u) = u :=
  match u with
  | ⟨_, _⟩ => rfl
-- END: ch11-psigma-subtype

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

-- BEGIN: ch11-point3
structure Point3 where
  mkPoint ::
  x : Nat := 0
  y : Nat := 0
  z : Nat := 0
  deriving Repr

def p6 : Point3 := { y := 2 }

def h : Point → Nat
  | { x := a, y := b } => a + b

theorem eta_law (p : Point) : p = ⟨p.x, p.y⟩ := rfl

#check Point3.mkPoint
#eval p6

/-- error: Unknown constant -/
#guard_msgs (error, drop info, substring := true) in
#check Point3.mk
-- END: ch11-point3

structure Rect where
  width : Nat := 1
  height : Nat := 1
  deriving Repr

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

-- BEGIN: ch11-right-laws
theorem mul_one (G : Group) (a : G.carrier) : G.mul a G.one = a :=
  left_cancel G (G.inv a) _ _ ((undo_left G a G.one).trans (G.inv_mul a).symm)

theorem mul_inv (G : Group) (a : G.carrier) : G.mul a (G.inv a) = G.one :=
  left_cancel G (G.inv a) _ _ ((undo_left G a (G.inv a)).trans (mul_one G (G.inv a)).symm)
-- END: ch11-right-laws

end Bundled

-- BEGIN: ch11-hierarchy
namespace Semigroup

structure Semigroup where
  carrier : Type
  nonempty : Nonempty carrier
  mul : carrier → carrier → carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)

structure Monoid extends Semigroup where
  one : carrier
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a

structure Group extends Monoid where
  inv : carrier → carrier
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

instance : CoeSort Semigroup Type := ⟨Semigroup.carrier⟩
instance : CoeSort Monoid Type := ⟨fun M => M.carrier⟩
instance : CoeSort Group Type := ⟨fun G => G.carrier⟩

def IsMonoid (S : Semigroup) : Prop :=
  ∃ e : S, (∀ a, S.mul e a = a) ∧ (∀ a, S.mul a e = a)

def IsGroup (S : Semigroup) : Prop :=
  ∃ e : S, (∀ a, S.mul e a = a) ∧ (∀ a, S.mul a e = a) ∧
    (∀ a, ∃ b, S.mul b a = e ∧ S.mul a b = e)

def IsAbelian (S : Semigroup) : Prop := ∀ a b : S, S.mul a b = S.mul b a

end Semigroup
-- END: ch11-hierarchy

end LeanBook.Ch11
