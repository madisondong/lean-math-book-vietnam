import LeanBook.Ch09

namespace Exercises.Ch09

open LeanBook.Ch09

-- 9.1. Chứng minh `add N.zero n = n` với mọi `n : N`.
-- 9.2. Chứng minh quy tắc độ dài với hai số hạng theo thứ tự `xs, ys`.
-- 9.3. Định nghĩa `map` trên `L` và chứng minh nó bảo toàn độ dài.

-- 9.4. Homework 4, câu 4.1–4.6. Trên kiểu N, chứng minh zero_add,
-- add_assoc, succ_add rồi add_comm. Định nghĩa mul theo đối số thứ hai.
-- Kiểm tra đâu là phần đệ quy trong hai kết quả mul_one và zero_mul.

-- 9.5. Homework 4, câu 4.7–4.10. Chứng minh append_nil và append_assoc,
-- định nghĩa map, chứng minh length_map. Dùng quy nạp trực tiếp
-- để viết length (append xs ys) = length xs + length ys.

-- 9.6. Homework 4, câu 8.1–8.2. Đoán trước khi nào hai vế dưới đây
-- bằng nhau theo định nghĩa. Sau đó kiểm tra bằng rfl hoặc #reduce.
-- 0+n = n, n*1 = n, 1*n = n, (n+1)+1 = n+2, 2*n = n+n,
-- n^1 = n, (n+1)-1 = n, (fun x => f x) = f, (p.1,p.2) = p,
-- [] ++ xs = xs, xs ++ [] = xs.

-- 9.7. Homework 4, câu 8.3–8.4. So sánh phép dựng lại hàm, cặp
-- và Bool. Tự viết một hàm đệ quy rồi tìm hai đẳng thức đúng,
-- trong đó chỉ một đẳng thức đóng được bằng rfl khi đối số là biến.

end Exercises.Ch09
