import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
import Mathlib.Data.Finset.Card

-- Mô hình và các phát biểu theo HexPath/Statement.lean của Peter Selinger.
-- Thông báo bản quyền và giấy phép MIT nằm ở LICENSES/HexPath.txt.
namespace LeanBook.Ch22

-- BEGIN: ch22-path-graph
open SimpleGraph in
theorem g1_6 : (pathGraph 4).Adj 1 2 ∧ ¬ (pathGraph 4).Adj 0 2 := by
  simp only [pathGraph_adj]
  decide

open SimpleGraph in
example : ∃ w : (pathGraph 4).Walk 0 2, w.length = 2 ∧ w.support = [0, 1, 2] := by
  have h01 : (pathGraph 4).Adj 0 1 := pathGraph_adj.mpr (Or.inl rfl)
  exact ⟨.cons h01 (.cons g1_6.1 .nil), rfl, rfl⟩
-- END: ch22-path-graph

-- BEGIN: ch22-model
abbrev Cell (n : ℕ) := Fin n × Fin n

def NextTo {n : ℕ} (x y : Cell n) : Prop :=
  (x.1.val = y.1.val ∧ x.2.val + 1 = y.2.val) ∨
  (x.1.val + 1 = y.1.val ∧ x.2.val = y.2.val) ∨
  (x.1.val + 1 = y.1.val ∧ x.2.val = y.2.val + 1)

def board (n : ℕ) : SimpleGraph (Cell n) := SimpleGraph.fromRel NextTo

def IsWinningConnection {n : ℕ} (S : Finset (Cell n)) : Prop :=
  ∃ (a b : Cell n) (w : (board n).Walk a b),
    a.1.val = 0 ∧ b.1.val = n - 1 ∧ ∀ x ∈ w.support, x ∈ S

def IsWinningPath {n : ℕ} (S : Finset (Cell n)) : Prop :=
  Minimal IsWinningConnection S
-- END: ch22-model

-- BEGIN: ch22-upper
def main_result : Prop :=
  ∀ (n : ℕ) (S : Finset (Cell n)), 6 ≤ n → IsWinningPath S →
    let k : ℚ := S.card
    (n % 4 = 0 → k ≤ (n : ℚ) ^ 2 / 2 - n / 4) ∧
    (n % 4 = 1 → k ≤ (n : ℚ) ^ 2 / 2 - n / 4 - 1 / 4) ∧
    (n % 4 = 2 → k ≤ (n : ℚ) ^ 2 / 2 - n / 4 - 1 / 2) ∧
    (n % 8 = 3 → k ≤ (n : ℚ) ^ 2 / 2 - n / 4 - 3 / 4) ∧
    (n % 8 = 7 → k ≤ (n : ℚ) ^ 2 / 2 - n / 4 + 1 / 4)
-- END: ch22-upper

-- BEGIN: ch22-sharpness
def sharpness_result : Prop :=
  ∀ n : ℕ, 6 ≤ n → n ≠ 9 → ∃ S : Finset (Cell n), IsWinningPath S ∧
    let k : ℚ := S.card
    (n % 4 = 0 → k = (n : ℚ) ^ 2 / 2 - n / 4) ∧
    (n % 4 = 1 → k = (n : ℚ) ^ 2 / 2 - n / 4 - 1 / 4) ∧
    (n % 4 = 2 → k = (n : ℚ) ^ 2 / 2 - n / 4 - 1 / 2) ∧
    (n % 8 = 3 → k = (n : ℚ) ^ 2 / 2 - n / 4 - 3 / 4) ∧
    (n % 8 = 7 → k = (n : ℚ) ^ 2 / 2 - n / 4 + 1 / 4)

-- END: ch22-sharpness

-- BEGIN: ch22-optimal
def OptimalLength (n k : ℕ) : Prop :=
  (∃ S : Finset (Cell n), IsWinningPath S ∧ S.card = k) ∧
  ∀ S : Finset (Cell n), IsWinningPath S → S.card ≤ k

def small_result : Prop :=
  OptimalLength 1 1 ∧ OptimalLength 2 2 ∧ OptimalLength 3 5 ∧
  OptimalLength 4 8 ∧ OptimalLength 5 11

def nine_result : Prop := OptimalLength 9 37
-- END: ch22-optimal

private def corner : Cell 1 := (0, 0)

private theorem corner_connection : IsWinningConnection {corner} := by
  refine ⟨corner, corner, SimpleGraph.Walk.nil, rfl, rfl, ?_⟩
  intro x hx
  simpa using hx

-- BEGIN: ch22-one
theorem optimal_one : OptimalLength 1 1 := by
  constructor
  · refine ⟨{corner}, ?_, by simp⟩
    refine ⟨corner_connection, ?_⟩
    intro S hS _
    obtain ⟨a, b, w, _, _, hmem⟩ := hS
    have ha : a ∈ S := hmem a (by simp)
    have hcorner : a = corner := Subsingleton.elim _ _
    simpa [hcorner] using ha
  · intro S _
    have hsub : S ⊆ {corner} := by
      intro a _
      have hcorner : a = corner := Subsingleton.elim _ _
      simp [hcorner]
    simpa using Finset.card_le_card hsub
-- END: ch22-one

-- BEGIN: ch22-crossing
private theorem crossing {a b : Cell 2} (w : (board 2).Walk a b)
    (ha : a.1.val = 0) (hb : b.1.val = 1) :
    ∃ x y, x.1.val = 0 ∧ y.1.val = 1 ∧ (board 2).Adj x y ∧
      x ∈ w.support ∧ y ∈ w.support := by
  induction w with
  | nil => omega
  | @cons a c b h w ih =>
    by_cases hc : c.1.val = 0
    · obtain ⟨x, y, hx, hy, hxy, hxs, hys⟩ := ih hc hb
      exact ⟨x, y, hx, hy, hxy, List.mem_cons_of_mem _ hxs, List.mem_cons_of_mem _ hys⟩
    · have hrow : c.1.val = 1 := by omega
      refine ⟨a, c, ha, hrow, h, ?_, ?_⟩
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ w.start_mem_support
-- END: ch22-crossing

private theorem pairConnection {a b : Cell 2}
    (ha : a.1.val = 0) (hb : b.1.val = 1) (hab : (board 2).Adj a b) :
    IsWinningConnection {a, b} := by
  refine ⟨a, b, .cons hab .nil, ha, hb, ?_⟩
  intro x hx
  simpa using hx

-- BEGIN: ch22-two
theorem optimal_two : OptimalLength 2 2 := by
  constructor
  · let a : Cell 2 := (0, 0)
    let b : Cell 2 := (1, 0)
    have hne : a ≠ b := fun h ↦ by
      have := congrArg (fun x : Cell 2 ↦ x.1.val) h
      contradiction
    have hab : (board 2).Adj a b := by
      change a ≠ b ∧ (NextTo a b ∨ NextTo b a)
      exact ⟨hne, Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    refine ⟨{a, b}, ⟨pairConnection rfl rfl hab, ?_⟩, by simp [hne]⟩
    intro T hT hsub
    obtain ⟨x, y, w, hx, hy, hmem⟩ := hT
    have hxa : x = a := by
      rcases Finset.mem_insert.mp (hsub (hmem x w.start_mem_support)) with h | h
      · exact h
      · have hxb := Finset.mem_singleton.mp h
        subst x
        contradiction
    have hyb : y = b := by
      rcases Finset.mem_insert.mp (hsub (hmem y w.end_mem_support)) with h | h
      · subst y
        contradiction
      · exact Finset.mem_singleton.mp h
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hxa ▸ hmem x w.start_mem_support
    · rw [Finset.mem_singleton.mp hz, ← hyb]
      exact hmem y w.end_mem_support
  · intro S hS
    obtain ⟨a, b, w, ha, hb, hm⟩ := hS.1
    obtain ⟨x, y, hx, hy, hxy, hxs, hys⟩ := crossing w ha hb
    have hsub : {x, y} ⊆ S := by
      intro z hz
      rcases Finset.mem_insert.mp hz with hz | hz
      · rw [hz]
        exact hm x hxs
      · rw [Finset.mem_singleton.mp hz]
        exact hm y hys
    have hle := Finset.card_le_card (hS.2 (pairConnection hx hy hxy) hsub)
    exact hle.trans (Finset.card_insert_le _ _ |>.trans (by simp))
-- END: ch22-two

-- BEGIN: ch22-axioms
#print axioms optimal_one
#print axioms optimal_two
-- END: ch22-axioms

end LeanBook.Ch22
