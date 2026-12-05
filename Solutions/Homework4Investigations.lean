/-! Lời giải các khảo sát A và B của Homework 4. -/

namespace Homework4Investigations
namespace Extensionality
universe u v

-- BEGIN: hw4-a-defeq
#reduce (fun n : Nat => n + 0)
#reduce (id : Nat → Nat)

example : (fun n => n + 0) = (id : Nat → Nat) := rfl
-- END: hw4-a-defeq

-- BEGIN: hw4-a-one-add
theorem one_add (x : Nat) : 1 + x = x + 1 := Nat.add_comm 1 x

/-- error: Type mismatch -/
#guard_msgs (substring := true) in
example : (fun x : Nat => 1 + x) = (fun x : Nat => x + 1) := rfl

theorem one_add_function : (fun x : Nat => 1 + x) = (fun x => x + 1) :=
  funext one_add
-- END: hw4-a-one-add

-- BEGIN: hw4-a-double
def double : Nat → Nat
  | 0 => 0
  | n + 1 => double n + 2

theorem double_eq_two_mul (n : Nat) : double n = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc
      double (n + 1) = double n + 2 := rfl
      _ = 2 * n + 2 := congrArg (fun k => k + 2) ih
      _ = 2 * (n + 1) := (Nat.mul_succ 2 n).symm

theorem double_function : double = (fun n => 2 * n) := funext double_eq_two_mul
-- END: hw4-a-double

-- BEGIN: hw4-a-without-funext
example (x : Nat) : (1 + x) + 0 = (x + 1) + 0 :=
  Eq.subst (motive := fun y => (1 + x) + 0 = y + 0) (one_add x) rfl

/-- error: Type mismatch -/
#guard_msgs (substring := true) in
example : (fun x : Nat => 1 + x) = (fun x : Nat => x + 1) := one_add
-- END: hw4-a-without-funext

-- BEGIN: hw4-a-eqext
def EqExt {A B : Type} (f g : A → B) : Prop := ∀ x : A, f x = g x

local infix:50 " ~ " => EqExt

theorem eq_iff_eqExt {A B : Type} (f g : A → B) : f = g ↔ f ~ g :=
  ⟨congrFun, funext⟩
-- END: hw4-a-eqext

-- BEGIN: hw4-a-curry
section
variable {A B C : Type u}

def curry (f : A × B → C) (a : A) (b : B) : C := f (a, b)
def uncurry (g : A → B → C) (p : A × B) : C := g p.1 p.2

example (f : A × B → C) (p : A × B) : uncurry (curry f) p = f p := rfl
example (g : A → B → C) (a : A) (b : B) : curry (uncurry g) a b = g a b := rfl

example (f : A × B → C) : uncurry (curry f) = f := rfl
example (g : A → B → C) : curry (uncurry g) = g := rfl

theorem uncurry_comp_curry : @uncurry A B C ∘ @curry A B C = id := rfl
theorem curry_comp_uncurry : @curry A B C ∘ @uncurry A B C = id := rfl
end
-- END: hw4-a-curry

-- BEGIN: hw4-a-dependencies
#print axioms funext
#print axioms eq_iff_eqExt
#print axioms congrFun
#print Quot.sound
-- END: hw4-a-dependencies

-- BEGIN: hw4-a-quotient
private def pointwise {A : Sort u} {B : A → Sort v}
    (f g : (x : A) → B x) : Prop := ∀ x, f x = g x

private def evalClass {A : Sort u} {B : A → Sort v}
    (q : Quot (@pointwise A B)) (x : A) : B x :=
  Quot.lift (fun f : (y : A) → B y => f x) (fun _ _ h => h x) q

theorem funext_from_quotient {A : Sort u} {B : A → Sort v}
    {f g : (x : A) → B x} (h : ∀ x, f x = g x) : f = g :=
  calc
    f = evalClass (Quot.mk (@pointwise A B) f) := rfl
    _ = evalClass (Quot.mk (@pointwise A B) g) :=
      congrArg evalClass (Quot.sound h)
    _ = g := rfl

#print axioms funext_from_quotient
-- END: hw4-a-quotient

-- BEGIN: hw4-a-three-principles
#print axioms propext

theorem proof_irrelevance (p : Prop) (h1 h2 : p) : h1 = h2 := rfl
example (p q : Prop) : (p ↔ q) → p = q := propext

#print axioms proof_irrelevance
-- END: hw4-a-three-principles

end Extensionality

namespace Equivalences
open Extensionality (curry uncurry curry_comp_uncurry uncurry_comp_curry)
universe u
variable {A B : Sort u}

-- BEGIN: hw4-b-definition
def isIso (f : A → B) : Prop :=
  ∃ g : B → A, (g ∘ f = id) ∧ (f ∘ g = id)

def isomorphic (X Y : Sort u) : Prop :=
  ∃ f : X → Y, isIso f
-- END: hw4-b-definition

-- BEGIN: hw4-b-compose
theorem isIso_id : isIso (id : A → A) := ⟨id, rfl, rfl⟩

theorem isIso_comp {C : Sort u} (f : A → B) (g : B → C) :
    isIso f → isIso g → isIso (g ∘ f) := by
  intro hf hg
  obtain ⟨f', hfl, hfr⟩ := hf
  obtain ⟨g', hgl, hgr⟩ := hg
  refine ⟨f' ∘ g', ?_, ?_⟩
  · apply funext
    intro x
    calc
      f' (g' (g (f x))) = f' (f x) := congrArg f' (congrFun hgl (f x))
      _ = x := congrFun hfl x
  · apply funext
    intro z
    calc
      g (f (f' (g' z))) = g (g' z) := congrArg g (congrFun hfr (g' z))
      _ = z := congrFun hgr z
-- END: hw4-b-compose

-- BEGIN: hw4-b-equivalence
theorem isomorphic_refl : isomorphic A A := ⟨id, isIso_id⟩

theorem isomorphic_symm : isomorphic A B → isomorphic B A :=
  fun ⟨f, g, hl, hr⟩ => ⟨g, f, hr, hl⟩

theorem isomorphic_trans {C : Sort u} :
    isomorphic A B → isomorphic B C → isomorphic A C :=
  fun ⟨f, hf⟩ ⟨g, hg⟩ => ⟨g ∘ f, isIso_comp f g hf hg⟩
-- END: hw4-b-equivalence

-- BEGIN: hw4-b-examples
theorem isomorphic_curry (A B C : Type u) :
    isomorphic (A × B → C) (A → B → C) :=
  ⟨curry, uncurry, uncurry_comp_curry, curry_comp_uncurry⟩

def assoc {A B C : Type u} (p : (A × B) × C) : A × (B × C) :=
  (p.1.1, (p.1.2, p.2))

def unassoc {A B C : Type u} (p : A × (B × C)) : (A × B) × C :=
  ((p.1, p.2.1), p.2.2)

theorem isomorphic_assoc (A B C : Type u) :
    isomorphic ((A × B) × C) (A × (B × C)) :=
  ⟨assoc, unassoc, rfl, rfl⟩
-- END: hw4-b-examples

-- BEGIN: hw4-b-idtoiso
theorem idtoiso : (A = B) → isomorphic A B :=
  fun h => Eq.subst (motive := fun X => isomorphic A X) h isomorphic_refl
-- END: hw4-b-idtoiso

-- BEGIN: hw4-b-two
inductive Two : Type where | a | b
inductive Two' : Type where | x | y

def toTwo' : Two → Two'
  | .a => .x
  | .b => .y

def fromTwo' : Two' → Two
  | .x => .a
  | .y => .b

theorem two_isomorphic : isomorphic Two Two' := by
  refine ⟨toTwo', fromTwo', ?_, ?_⟩
  · funext t
    cases t <;> rfl
  · funext t
    cases t <;> rfl
-- END: hw4-b-two

-- BEGIN: hw4-b-attempts
/-- error: Type mismatch -/
#guard_msgs (substring := true) in
example : Two = Two' := rfl

/-- error: Tactic -/
#guard_msgs (substring := true) in
example : ¬(Two = Two') := by
  intro h
  contradiction

theorem different_if_predicate (P : Type → Prop)
    (h : P Two) (hn : ¬ P Two') : ¬(Two = Two') :=
  fun e => hn (Eq.subst (motive := P) e h)
-- END: hw4-b-attempts

-- BEGIN: hw4-b-transport
def HasDistinctPair (X : Type) : Prop :=
  ∃ x y : X, x ≠ y

theorem two_has_distinct_pair : HasDistinctPair Two :=
  ⟨Two.a, Two.b, fun h => Two.noConfusion h⟩

theorem two_eq_from_ua (ua : ∀ X Y : Type, isomorphic X Y ↔ X = Y) :
    Two = Two' :=
  (ua Two Two').mp two_isomorphic

theorem two'_has_distinct_pair_from_ua
    (ua : ∀ X Y : Type, isomorphic X Y ↔ X = Y) : HasDistinctPair Two' :=
  Eq.subst (motive := HasDistinctPair) (two_eq_from_ua ua) two_has_distinct_pair
-- END: hw4-b-transport

-- BEGIN: hw4-b-self-iso
example (h1 h2 : A = B) : h1 = h2 := rfl

def swapTwo : Two → Two
  | .a => .b
  | .b => .a

theorem isIso_swapTwo : isIso swapTwo :=
  ⟨swapTwo, funext (fun x => by cases x <;> rfl), funext (fun x => by cases x <;> rfl)⟩

theorem swapTwo_ne_id : swapTwo ≠ (id : Two → Two) :=
  fun h => Two.noConfusion (congrFun h Two.a)
-- END: hw4-b-self-iso

-- BEGIN: hw4-b-prop
theorem isomorphic_iff_iff (A B : Prop) : isomorphic A B ↔ (A ↔ B) :=
  ⟨fun ⟨f, g, _, _⟩ => ⟨f, g⟩, fun h => ⟨h.mp, h.mpr, rfl, rfl⟩⟩

theorem ua_prop (A B : Prop) : isomorphic A B ↔ (A = B) :=
  ⟨fun h => propext ((isomorphic_iff_iff A B).mp h), idtoiso⟩
-- END: hw4-b-prop

-- BEGIN: hw4-b-iso-equiv
def isEquiv (f : A → B) : Prop :=
  (∃ g : B → A, g ∘ f = id) ∧ (∃ h : B → A, f ∘ h = id)

theorem isoToEquiv (f : A → B) : isIso f ↔ isEquiv f := by
  constructor
  · intro ⟨g, hl, hr⟩
    exact ⟨⟨g, hl⟩, ⟨g, hr⟩⟩
  · intro ⟨⟨g, hg⟩, ⟨h, hh⟩⟩
    have same : g = h :=
      calc
        g = g ∘ id := rfl
        _ = g ∘ (f ∘ h) := congrArg (fun k : B → B => g ∘ k) hh.symm
        _ = (g ∘ f) ∘ h := rfl
        _ = id ∘ h := congrArg (fun k : A → A => k ∘ h) hg
        _ = h := rfl
    exact ⟨g, hg, (congrArg (fun k : B → A => f ∘ k) same).trans hh⟩
-- END: hw4-b-iso-equiv

end Equivalences
end Homework4Investigations
