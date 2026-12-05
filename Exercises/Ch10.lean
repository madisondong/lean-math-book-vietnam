import LeanBook.Ch10

namespace Exercises.Ch10

open LeanBook.Ch10

-- 10.1. Định nghĩa `Odd` bằng hai quy tắc: bắt đầu ở 1 và cộng 2.
-- 10.2. Chứng minh trong một mệnh đề rằng 6 chẵn và 3 không chẵn.
-- 10.3. Chứng minh `Collatz 5` bằng các constructor của `Collatz`.

-- 10.4. Homework 5, câu 1.1–1.3. Tự viết lại hai phép chiếu
-- của Logic.And và quy tắc phân nhánh của Logic.Or.

-- 10.5. Homework 5, câu 2.1–2.5. Dùng Odd để chứng minh
-- nine_odd, four_not_odd, remove_two và add_four. So sánh
-- Odd (n+2) → Odd n với ¬ (∀ n, Odd n → Odd (n-2)).

-- 10.6. Homework 5, câu 3.1–3.8. Chứng minh even_to_odd và
-- odd_to_even. Chứng minh odd_add_odd, tương đương odd_udd, rồi
-- chứng minh even_or_odd và not_even_and_odd. Trình bày hai chiều
-- của trường hợp chẵn (3.7) và odd_iff_double cho trường hợp lẻ (3.8).

-- 10.7. Homework 5, câu 4.1–4.3. So sánh LabeledChain với CountedChain
-- bằng hai giá trị có hai lần step và một giá trị có ba lần step.
-- Viết lại Vec, Vec.head, Vec.toList và Vec.length_toList.

-- 10.8. Homework 5, câu 4.4–4.7. Khai báo Le, Le' và Reach
-- theo các quy tắc trong sách. Dựng chứng cứ Le 2 4 và Le' 2 4,
-- kiểm tra Reach với bước m ↦ m+1, rồi chứng minh le_iff_le'.

end Exercises.Ch10
