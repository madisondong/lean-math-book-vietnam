import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Setoid.Basic

namespace Solutions.Homework5Incidence.Geometry

-- BEGIN: hw5-incidence-axioms
structure IncidenceGeometry where
  Point : Type
  Line : Type
  On : Point → Line → Prop
  line_through : ∀ p q : Point, p ≠ q → ∃ l : Line, On p l ∧ On q l
  line_unique : ∀ (p q : Point) (l m : Line),
    p ≠ q → On p l → On q l → On p m → On q m → l = m
  two_points : ∀ l : Line, ∃ p q : Point, p ≠ q ∧ On p l ∧ On q l
  three_points : ∃ p q r : Point,
    p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ ¬ ∃ l : Line, On p l ∧ On q l ∧ On r l

theorem at_most_one_common_point (G : IncidenceGeometry)
    (l m : G.Line) (p q : G.Point) :
    l ≠ m → p ≠ q → G.On p l → G.On q l → G.On p m → G.On q m → False := by
  intro hlm hpq hpl hql hpm hqm
  exact hlm (G.line_unique p q l m hpq hpl hql hpm hqm)
-- END: hw5-incidence-axioms

-- BEGIN: hw5-incidence-triangle
inductive Vertex where
  | a | b | c
  deriving DecidableEq

instance : Fintype Vertex where
  elems := {.a, .b, .c}
  complete p := by cases p <;> decide

open Vertex in
def third : Vertex → Vertex → Vertex
  | a, b | b, a => c
  | a, c | c, a => b
  | b, c | c, b => a
  | p, _ => p

theorem third_spec (p q : Vertex) (hpq : p ≠ q) :
    p ≠ third p q ∧ q ≠ third p q := by
  cases p <;> cases q <;> first | exact (hpq rfl).elim | decide

def triangle : IncidenceGeometry where
  Point := Vertex
  Line := Vertex
  On p l := p ≠ l
  line_through p q hpq := ⟨third p q, third_spec p q hpq⟩
  line_unique := by decide
  two_points := by decide
  three_points := by decide
-- END: hw5-incidence-triangle

-- BEGIN: hw5-incidence-playfair
def Parallel (G : IncidenceGeometry) (l m : G.Line) : Prop :=
  ¬ ∃ p : G.Point, G.On p l ∧ G.On p m

def Playfair (G : IncidenceGeometry) : Prop :=
  ∀ (l : G.Line) (p : G.Point), ¬ G.On p l →
    ∃ m : G.Line, G.On p m ∧ Parallel G l m

theorem triangle_not_playfair : ¬ Playfair triangle := by
  intro h
  obtain ⟨m, ham, hpar⟩ := h Vertex.a Vertex.a (fun haa => haa rfl)
  obtain ⟨ha, hm⟩ := third_spec Vertex.a m ham
  exact hpar ⟨third Vertex.a m, Ne.symm ha, Ne.symm hm⟩
-- END: hw5-incidence-playfair

-- BEGIN: hw5-incidence-four-points
abbrev Edge := {pq : Fin 4 × Fin 4 // pq.1 < pq.2}

abbrev edgeOn (p : Fin 4) (l : Edge) : Prop :=
  p = l.val.1 ∨ p = l.val.2

def fourPoint : IncidenceGeometry where
  Point := Fin 4
  Line := Edge
  On := edgeOn
  line_through := by decide
  line_unique := by decide
  two_points l := ⟨l.val.1, l.val.2, ne_of_lt l.property, Or.inl rfl, Or.inr rfl⟩
  three_points := by decide

theorem fourPoint_playfair : Playfair fourPoint := by
  change ∀ (l : Edge) (p : Fin 4), ¬ edgeOn p l →
    ∃ m : Edge, edgeOn p m ∧ ¬ ∃ q : Fin 4, edgeOn q l ∧ edgeOn q m
  decide

example : Fintype.card (Fin 4) = 4 ∧ Fintype.card Edge = 6 := by decide

theorem playfair_independent :
    (¬ ∀ G : IncidenceGeometry, Playfair G) ∧
    (¬ ∀ G : IncidenceGeometry, ¬ Playfair G) :=
  ⟨fun h => triangle_not_playfair (h triangle), fun h => h fourPoint fourPoint_playfair⟩
-- END: hw5-incidence-four-points

-- BEGIN: hw5-incidence-fano
abbrev fanoOn (p l : Fin 7) : Prop :=
  p - l = 0 ∨ p - l = 1 ∨ p - l = 3

def fano : IncidenceGeometry where
  Point := Fin 7
  Line := Fin 7
  On := fanoOn
  line_through := by decide
  line_unique := by decide
  two_points := by decide
  three_points := by decide

theorem fano_lines_meet : ∀ (l m : fano.Line), l ≠ m →
    ∃! p : fano.Point, fano.On p l ∧ fano.On p m := by
  have meet : ∀ l m : Fin 7, l ≠ m →
      ∃ p : Fin 7, fanoOn p l ∧ fanoOn p m := by decide
  intro l m hlm
  obtain ⟨p, hpl, hpm⟩ := meet l m hlm
  refine ⟨p, ⟨hpl, hpm⟩, ?_⟩
  intro q hq
  by_contra hqp
  exact at_most_one_common_point fano l m q p hlm hqp hq.1 hpl hq.2 hpm
-- END: hw5-incidence-fano

-- BEGIN: hw5-incidence-cardinalities
example : Fintype.card Vertex = 3 ∧ Fintype.card (Fin 7) = 7 := by decide

example : ∀ l : Vertex, Fintype.card {p : Vertex // p ≠ l} = 2 := by decide

example : ∀ l : Fin 7, Fintype.card {p : Fin 7 // fanoOn p l} = 3 := by decide
-- END: hw5-incidence-cardinalities

-- BEGIN: hw5-incidence-pairs
structure PairRep (G : IncidenceGeometry) where
  first : G.Point
  second : G.Point
  distinct : first ≠ second

noncomputable def lineOf (G : IncidenceGeometry) (x : PairRep G) : G.Line :=
  Classical.choose (G.line_through x.first x.second x.distinct)

theorem lineOf_spec (G : IncidenceGeometry) (x : PairRep G) :
    G.On x.first (lineOf G x) ∧ G.On x.second (lineOf G x) :=
  Classical.choose_spec (G.line_through x.first x.second x.distinct)

theorem same_line_iff (G : IncidenceGeometry) (x y : PairRep G) :
    lineOf G x = lineOf G y ↔
      G.On y.first (lineOf G x) ∧ G.On y.second (lineOf G x) := by
  constructor
  · intro h
    rw [h]
    exact lineOf_spec G y
  · intro h
    obtain ⟨hy₁, hy₂⟩ := lineOf_spec G y
    exact G.line_unique y.first y.second _ _ y.distinct h.1 h.2 hy₁ hy₂
-- END: hw5-incidence-pairs

-- BEGIN: hw5-incidence-quotient
noncomputable def PairLine (G : IncidenceGeometry) : Type :=
  Quotient (Setoid.ker (lineOf G))

noncomputable def pairLineEquiv (G : IncidenceGeometry) : PairLine G ≃ G.Line :=
  Equiv.ofBijective (Setoid.kerLift (lineOf G))
    ⟨Setoid.kerLift_injective _, by
      intro l
      obtain ⟨p, q, hpq, hpl, hql⟩ := G.two_points l
      let x : PairRep G := ⟨p, q, hpq⟩
      obtain ⟨hx₁, hx₂⟩ := lineOf_spec G x
      exact ⟨⟦x⟧, G.line_unique p q _ l hpq hx₁ hx₂ hpl hql⟩⟩
-- END: hw5-incidence-quotient

end Solutions.Homework5Incidence.Geometry
