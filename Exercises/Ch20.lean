import LeanBook.Ch20
import LeanBook.CompactPrime

-- Bài tập Chương 20.
--
-- 20.1. Dùng LeanBook.Ch20.cosetCoordinates để chứng minh
-- Nat.card G = Nat.card (G ⧸ H) * Nat.card H.
-- Với [Finite G], từ đó suy ra Nat.card H ≤ Nat.card G.
--
-- 20.2. Nếu p nguyên tố và Nat.card G = p ^ 2 thì G giao hoán.
-- Tìm bổ đề về tính cyclic của thương theo tâm.
--
-- 20.3. Giả sử trong một nhóm các bình phương đôi một giao hoán
-- và các lập phương đôi một giao hoán. Chứng minh nhóm giao hoán.
-- Một hướng là xét giao hoán tử của u = x² và v = y³, rồi chứng minh
-- giao hoán tử đó ở tâm, có bình phương và lập phương bằng đơn vị.
--
-- 20.4. Lean Compact Course, buổi 5, tr. 14. Định nghĩa isGCD a b d
-- bằng ba điều kiện chia hết. Với [CommMonoidWithZero R] [GCDMonoid R],
-- chứng minh gcd a b thỏa isGCD. Sau đó chứng minh Irreducible p → Prime p
-- bằng cách xét IsUnit (gcd p a) khi p ∣ a * b.
