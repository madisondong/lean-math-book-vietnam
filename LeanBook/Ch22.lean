import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
import Mathlib.Data.Finset.Card

-- Mô hình và các phát biểu theo HexPath/Statement.lean của Peter Selinger.
-- Thông báo bản quyền và giấy phép MIT nằm ở LICENSES/HexPath.txt.
namespace LeanBook.Ch22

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

def sharpness_result : Prop :=
  ∀ n : ℕ, 6 ≤ n → n ≠ 9 → ∃ S : Finset (Cell n), IsWinningPath S ∧
    let k : ℚ := S.card
    (n % 4 = 0 → k = (n : ℚ) ^ 2 / 2 - n / 4) ∧
    (n % 4 = 1 → k = (n : ℚ) ^ 2 / 2 - n / 4 - 1 / 4) ∧
    (n % 4 = 2 → k = (n : ℚ) ^ 2 / 2 - n / 4 - 1 / 2) ∧
    (n % 8 = 3 → k = (n : ℚ) ^ 2 / 2 - n / 4 - 3 / 4) ∧
    (n % 8 = 7 → k = (n : ℚ) ^ 2 / 2 - n / 4 + 1 / 4)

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

-- BEGIN: ch22-axioms
#print axioms optimal_one
-- END: ch22-axioms

end LeanBook.Ch22
