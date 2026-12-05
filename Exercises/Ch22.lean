import LeanBook.Ch22

-- Homework 8 rèn đối chiếu phát biểu. Chương 22 áp dụng vào mô hình Hex.
-- 22.1. Với S : Finset (Cell 0), chứng minh ¬ IsWinningConnection S.
-- 22.2. Dùng norm_num trên ℚ để tính cận cho n = 7 và n = 9.
-- 22.3. Đọc Main.lean của dự án Hex và ghi riêng tiên đề của từng kết quả.
-- 22.4. Phân biệt hai ô liền nhau theo đường thắng với hai ô liên tiếp
-- dọc biên vùng A. Đọc predA và điều kiện của equation2_eq trong RegionA.lean.
--
-- Buổi 4 BGSMath, câu 1.7 và phần mở rộng:
-- Dùng SimpleGraph.fromRel với quan hệ j = i + 1 trên Fin 4 để tạo square.
-- Chứng minh g1_7: square.Adj 0 3 ∧ ¬ square.Adj 0 2.
-- Dựng thêm một w : square.Walk 0 2 qua đỉnh 3, rồi chứng minh
-- w.length = 2 và w.support = [0, 3, 2].
