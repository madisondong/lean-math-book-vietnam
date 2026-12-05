/-! Lời giải Chương 8. -/

namespace Solutions.Ch08

-- BEGIN: ch08-old-1-solution
example (a b c : Nat) : a + b + c = a + (c + b) :=
  calc
    a + b + c = a + (b + c) := Nat.add_assoc a b c
    _ = a + (c + b) :=
      Eq.subst (motive := fun t => a + (b + c) = a + t) (Nat.add_comm b c) rfl
-- END: ch08-old-1-solution

-- BEGIN: ch08-old-5-solution
example {A : Type} {a b c : A} (hab : a = b) (hbc : b = c) : a = c :=
  Eq.subst (motive := fun x => a = x) hbc hab
-- END: ch08-old-5-solution

-- BEGIN: ch08-old-6-solution
inductive Heading where
  | north | east | south | west

def halfTurn : Heading → Heading
  | .north => .south
  | .east => .west
  | .south => .north
  | .west => .east

example : halfTurn (halfTurn Heading.east) = Heading.east := rfl
-- END: ch08-old-6-solution

-- Homework 4, câu 1.1–1.10. Dùng hạng chứng minh.
-- BEGIN: ch08-old-2-solution
section

variable (a b c d : Nat)

example : a + b = c → b + a = c := fun h => (Nat.add_comm b a).trans h
example : a * 1 + 0 * b = a :=
  (congrArg (fun t => a * 1 + t) (Nat.zero_mul b)).trans (Nat.mul_one a)
example : a = b + c → a * d = b * d + c * d :=
  fun h => (congrArg (fun t => t * d) h).trans (Nat.add_mul b c d)
example : a + b + c = a + (c + b) :=
  (Nat.add_assoc a b c).trans (congrArg (Nat.add a) (Nat.add_comm b c))
example : (a + b) + c = (b + a) + c :=
  congrArg (fun t => t + c) (Nat.add_comm a b)
example : a * (b * c) = b * (a * c) :=
  ((Nat.mul_assoc a b c).symm.trans
    (congrArg (fun t => t * c) (Nat.mul_comm a b))).trans (Nat.mul_assoc b a c)
example : a ^ 2 = a * a := congrArg (fun t => t * a) (Nat.one_mul a)
example : a + c = c + b → a = b :=
  fun h => Nat.add_right_cancel (h.trans (Nat.add_comm c b))
example : ∃ n : Nat, a + b + n = a + (b + c) := ⟨c, Nat.add_assoc a b c⟩
example : (∀ n : Nat, a + n = n + b) ↔ a = b :=
  ⟨fun h => (h 0).trans (Nat.zero_add b), fun h n => h ▸ Nat.add_comm a n⟩

end
-- END: ch08-old-2-solution

-- BEGIN: ch08-old-2-substitution
-- Homework 4, câu 2.1 ở trên, tiếp theo là 2.2–2.4.
example (n m : Nat) (h : n = m) : m + 1 = n + 1 :=
  Eq.subst (motive := fun t => t + 1 = n + 1) h rfl

example {A B : Type} {a b : A} (R : A → B → Prop) :
    a = b → (∀ y : B, R a y) → ∀ y : B, R b y :=
  fun h ha => Eq.subst (motive := fun t => ∀ y : B, R t y) h ha

example {A : Type} (a : A) (P : A → Prop) : (∃ x : A, x = a ∧ P x) ↔ P a :=
  ⟨fun ⟨_, h, hp⟩ => Eq.subst (motive := P) h hp, fun ha => ⟨a, rfl, ha⟩⟩
-- END: ch08-old-2-substitution

-- BEGIN: ch08-old-2-calculations
-- Homework 4, câu 3.1–3.6. Mỗi dòng calc nêu một biến đổi.
example (x y z : Nat) : x = y + 1 → y = z * z → x = z * z + 1 :=
  fun h₁ h₂ => calc
    x = y + 1 := h₁
    _ = z * z + 1 := congrArg (fun t => t + 1) h₂

example (x : Nat) : x = 2 * x - 1 → x = 2 * (2 * x - 1) - 1 :=
  fun h => calc
    x = 2 * x - 1 := h
    _ = 2 * (2 * x - 1) - 1 := congrArg (fun t => 2 * t - 1) h

example (a b : Nat) : (a + 1) * (b + 1) = a * b + a + b + 1 :=
  calc
    (a + 1) * (b + 1) = (a + 1) * b + (a + 1) * 1 := Nat.mul_add _ _ _
    _ = (a + 1) * b + (a + 1) := congrArg (Nat.add ((a + 1) * b)) (Nat.mul_one _)
    _ = (a * b + 1 * b) + (a + 1) := congrArg (fun t => t + (a + 1)) (Nat.add_mul _ _ _)
    _ = (a * b + b) + (a + 1) := congrArg (fun t => (a * b + t) + (a + 1)) (Nat.one_mul b)
    _ = (a * b + b + a) + 1 := (Nat.add_assoc (a * b + b) a 1).symm
    _ = (a * b + a + b) + 1 := congrArg (fun t => t + 1) (Nat.add_right_comm _ _ _)

example (x y : Nat) (h₁ : x + y = 10) (h₂ : y = 2 * x) : 3 * x = 10 :=
  calc
    3 * x = (1 + 2) * x := rfl
    _ = 1 * x + 2 * x := Nat.add_mul 1 2 x
    _ = x + 2 * x := congrArg (fun t => t + 2 * x) (Nat.one_mul x)
    _ = x + y := congrArg (Nat.add x) h₂.symm
    _ = 10 := h₁

example (f : Nat → Nat) (h0 : f 0 = 1) (h : ∀ n : Nat, f (n + 1) = f n + 2) :
    f 3 = 7 :=
  calc
    f 3 = f 2 + 2 := h 2
    _ = f 1 + 2 + 2 := congrArg (fun t => t + 2) (h 1)
    _ = f 0 + 2 + 2 + 2 := congrArg (fun t => t + 2 + 2) (h 0)
    _ = 7 := congrArg (fun t => t + 2 + 2 + 2) h0

example (m : Nat → Nat → Nat) (e a b c : Nat)
    (assoc : ∀ x y z, m (m x y) z = m x (m y z))
    (unitl : ∀ x, m e x = x) (unitr : ∀ x, m x e = x)
    (h₁ : m a b = e) (h₂ : m b c = e) : a = c :=
  calc
    a = m a e := (unitr a).symm
    _ = m a (m b c) := congrArg (m a) h₂.symm
    _ = m (m a b) c := (assoc a b c).symm
    _ = m e c := congrArg (fun t => m t c) h₁
    _ = c := unitl c
-- END: ch08-old-2-calculations

-- BEGIN: ch08-old-3-solution
-- Homework 4, câu 5.1–5.5. Cùng đẳng thức với cú pháp khác.
example (a : Nat) : a ^ 2 = a * a :=
  have h : 1 * a = a := Nat.one_mul a
  congrArg (fun t => t * a) h

example (a b c d : Nat) (h : a = b + c) : a * d = b * d + c * d :=
  match a, h with
  | _, rfl => Nat.add_mul b c d

example (a b c : Nat) : a + b + c = a + (c + b) :=
  show a + b + c = a + (c + b) from
    (Nat.add_assoc a b c).trans (congrArg (Nat.add a) (Nat.add_comm b c))

example (a b c : Nat) : a * (b * c) = b * (a * c) :=
  calc
    a * (b * c) = (a * b) * c := (Nat.mul_assoc a b c).symm
    _ = (b * a) * c := congrArg (fun t => t * c) (Nat.mul_comm a b)
    _ = b * (a * c) := Nat.mul_assoc b a c

example (a b c : Nat) : (a + b) + c = (b + a) + c := Nat.add_comm a b ▸ rfl
-- END: ch08-old-3-solution

-- BEGIN: ch08-old-3-signals
-- Homework 4, câu 6.1–6.4.
namespace Signals

inductive Signal where
  | red | amber | green

def next : Signal → Signal
  | .red => .green
  | .green => .amber
  | .amber => .red

example : next (next (next .red)) = .red := rfl

theorem three_steps : ∀ s : Signal, next (next (next s)) = s
  | .red => rfl
  | .amber => rfl
  | .green => rfl

example (P : Signal → Prop) :
    (∃ s : Signal, P (next (next (next s)))) ↔ (∃ s : Signal, P s) :=
  ⟨fun ⟨s, h⟩ => ⟨s, three_steps s ▸ h⟩,
    fun ⟨s, h⟩ => ⟨s, (three_steps s).symm ▸ h⟩⟩

end Signals
-- END: ch08-old-3-signals

-- BEGIN: ch08-old-4-solution
-- Homework 4, câu 7.1–7.4. Mở rộng từ Nat sang ba kiểu tùy ý.
def curry {A B C : Type} (f : A × B → C) (a : A) (b : B) : C := f (a, b)

def uncurry {A B C : Type} (f : A → B → C) (ab : A × B) : C := f ab.1 ab.2

example {A B C : Type} (f : A × B → C) (p : A × B) : uncurry (curry f) p = f p := rfl
example {A B C : Type} (g : A → B → C) (a : A) (b : B) : curry (uncurry g) a b = g a b := rfl
example {A B C : Type} (f : A × B → C) : uncurry (curry f) = f := funext (fun _ => rfl)
example {A B C : Type} (g : A → B → C) : curry (uncurry g) = g := funext (fun _ => rfl)
example {A B C : Type} : @uncurry A B C ∘ @curry A B C = id := funext (fun _ => rfl)
example {A B C : Type} : @curry A B C ∘ @uncurry A B C = id := funext (fun _ => rfl)
-- END: ch08-old-4-solution

-- BEGIN: ch08-old-4-indiscernibility
-- Homework 4, câu 9.1–9.5.
def Indisc {A : Type} (a b : A) : Prop := ∀ P : A → Prop, P a → P b

theorem eq_of_indisc {A : Type} (a b : A) (h : Indisc a b) : a = b :=
  h (fun t => a = t) rfl

theorem indisc_iff_eq {A : Type} (a b : A) : Indisc a b ↔ a = b :=
  ⟨eq_of_indisc a b, fun h P ha => Eq.subst (motive := P) h ha⟩

theorem indisc_symm {A : Type} {a b : A} (h : Indisc a b) : Indisc b a :=
  (indisc_iff_eq b a).mpr (eq_of_indisc a b h).symm

example {A : Type} (a b : A) (h : ∀ P : A → Prop, P a ↔ P b) : a = b :=
  (h (fun t => a = t)).mp rfl

def P (_ : Nat) : Prop := True
example : P 0 → P 1 := fun _ => True.intro
example : ¬ ((0 : Nat) = 1) := Nat.zero_ne_one
-- END: ch08-old-4-indiscernibility

-- BEGIN: ch08-old-4-rules
-- Homework 4, câu 9.6. Thao tác trên quan hệ tự định nghĩa.
namespace Leibniz

def LEq {A : Type} (a b : A) : Prop := ∀ P : A → Prop, P a → P b

theorem refl {A : Type} (a : A) : LEq a a := fun _ h => h

theorem subst {A : Type} {a b : A} (P : A → Prop) (h : LEq a b) : P a → P b :=
  h P

theorem symm {A : Type} {a b : A} (h : LEq a b) : LEq b a :=
  h (fun t => LEq t a) (refl a)

theorem trans {A : Type} {a b c : A} (h₁ : LEq a b) (h₂ : LEq b c) : LEq a c :=
  fun P ha => h₂ P (h₁ P ha)

theorem congr {A B : Type} {a b : A} (f : A → B) (h : LEq a b) : LEq (f a) (f b) :=
  fun P => h (fun t => P (f t))

end Leibniz
-- END: ch08-old-4-rules

end Solutions.Ch08
