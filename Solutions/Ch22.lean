import LeanBook.Ch22
import Mathlib.Tactic.NormNum

namespace Solutions.Ch22
open LeanBook.Ch22

-- BEGIN: ch22-old-1-solution
example (S : Finset (Cell 0)) : ¬ IsWinningConnection S := by
  intro h
  obtain ⟨a, _, _, _, _, _⟩ := h
  exact Fin.elim0 a.1
-- END: ch22-old-1-solution

-- BEGIN: ch22-old-2-solution
example : (7 : ℚ) ^ 2 / 2 - 7 / 4 + 1 / 4 = 23 := by norm_num

example : (9 : ℚ) ^ 2 / 2 - 9 / 4 - 1 / 4 = 38 := by norm_num

example : ∃ (a : Cell 1) (w : (board 1).Walk a a),
    w.length = 0 ∧ w.support = [a] ∧ IsWinningConnection {a} := by
  let a : Cell 1 := (0, 0)
  let w : (board 1).Walk a a := .nil
  refine ⟨a, w, rfl, rfl, a, a, w, rfl, rfl, ?_⟩
  intro x hx
  simpa [w] using hx
-- END: ch22-old-2-solution

-- README gốc ghi Hex.main phụ thuộc propext, Classical.choice, Quot.sound.
-- Hex.main_nine có thêm Hex.dpMax_nine._native.native_decide.ax_1_1.
-- Kết quả này nói về bản dựng gốc của tác giả.

-- BEGIN: ch22-old-3-local-audit
#print nine_result
#print axioms optimal_one
-- END: ch22-old-3-local-audit

-- 22.4. Hai ô trên biên thuộc hai thành phần nếu có ô trống nằm
-- giữa chúng theo thứ tự duyệt biên. Ở vùng A, predA lấy ô bên
-- trái trên cạnh trên hoặc ô chéo lên phải trên cạnh phải.
-- equation2_eq dùng LocalPath n B và 1 ≤ n cho chính vùng A.

-- BEGIN: ch22-old-4-solution
example : (board 4).Adj (0, 1) (1, 1) ∧
    (0, 0) ∉ ({(0, 1), (1, 1)} : Finset (Cell 4)) ∧
    (0, 2) ∉ ({(0, 1), (1, 1)} : Finset (Cell 4)) := by
  simp only [board, SimpleGraph.fromRel_adj, NextTo]
  decide
-- END: ch22-old-4-solution

-- BEGIN: ch22-ex-square
def square : SimpleGraph (Fin 4) := SimpleGraph.fromRel fun i j => j = i + 1

theorem g1_7 : square.Adj 0 3 ∧ ¬ square.Adj 0 2 := by
  simp only [square, SimpleGraph.fromRel_adj]
  decide

example : ∃ w : square.Walk 0 2, w.length = 2 ∧ w.support = [0, 3, 2] := by
  have h32 : square.Adj 3 2 := by
    simp only [square, SimpleGraph.fromRel_adj]
    decide
  exact ⟨.cons g1_7.1 (.cons h32 .nil), rfl, rfl⟩
-- END: ch22-ex-square

end Solutions.Ch22
