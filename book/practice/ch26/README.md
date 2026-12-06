# Thực hành Chương 26

Bài thực hành bắt đầu bằng [bản thảo `paper.tex`](paper.tex) và [chứng minh một chiều `Draft.lean`](Draft.lean). Bảy tệp trong [`outputs/`](outputs/) là bản đối chiếu đã biên tập từ một lượt chạy. Mỗi thư mục đánh số theo lượt tạo tệp. [Chương 26 trong PDF](../../../output/pdf/lean-math-vi.pdf#page=209) · [Nội dung các yêu cầu trong mã LaTeX](../../chapters/ch26.tex).

## Dựng và kiểm tra bộ mẫu từ một bản clone sạch

Cần Git, [elan](https://lean-lang.org/install/), Python 3, `make`, LuaLaTeX, `latexmk` và các gói LaTeX `babel-vietnamese`, `amssymb`, `amsthm`. Lần đầu cần kết nối mạng để lấy phiên bản Lean và các gói phụ thuộc đã chốt. Chạy các lệnh sau trong shell trên macOS, Linux hoặc WSL.

```sh
git clone --branch dev --single-branch https://github.com/madisondong/lean-math-book-vietnam.git
cd lean-math-book-vietnam
make check-ch26
```

Lệnh lấy bộ đệm Mathlib cho `Mathlib.Data.Set.Image`, rồi dựng lại bộ mẫu đã lưu theo thứ tự năm lượt.

1. Dựng `Showcase.lean` và kiểm tra phát biểu về ảnh của giao.
2. Kiểm tra hai chữ ký Mathlib và phản ví dụ trên `Bool` trong `AUDIT.md`.
3. Đối chiếu nhãn và nội dung định lý với `paper.tex`, kiểm tra bản thiết kế và dựng `refactored.tex` thành PDF riêng.
4. Dựng `Proof.lean` để kiểm tra chứng minh và khai báo đối chiếu với phát biểu.
5. Đối chiếu chữ ký và danh sách tiên đề với `CHECK.md`, rà `sorry` và `admit`, rồi kiểm tra nội dung các tệp trước và sau lượt rà.

Lệnh báo lỗi bằng mã thoát khác `0`. Mỗi lần chạy tạo một thư mục có tên dạng `build/ch26-check-*` và in đường dẫn để bạn mở các tệp, nhật ký và `refactored.pdf`. Bạn có thể chạy lại trong cùng bản clone, kể cả khi đang làm bài trong `LeanBook/Ch26/Practice/`.

## Gửi lần lượt năm yêu cầu

Để tự gửi các yêu cầu trong sách, chạy từ gốc kho và dùng một thư mục `Practice` mới cho bài làm.

```sh
lake exe cache get Mathlib.Data.Set.Image
mkdir LeanBook/Ch26/Practice &&
  cp book/practice/ch26/paper.tex book/practice/ch26/Draft.lean \
    LeanBook/Ch26/Practice/
```

Dùng `rg` (ripgrep) nếu muốn chạy lệnh tra định nghĩa trong chương. Mở gốc kho cho công cụ có thể đọc tệp, viết mã và chạy lệnh. Gửi từng yêu cầu như in trong sách, rồi mở tệp vừa tạo trong `LeanBook/Ch26/Practice/` trước khi gửi yêu cầu tiếp theo. Dùng bảng dưới đây để tìm bản đối chiếu và biết lượt sau cần gì.

| Lượt | Tệp hay kết quả cần có | Bản đối chiếu |
| --- | --- | --- |
| 1. Viết phát biểu | Tạo `Showcase.lean` từ định lý trong `paper.tex`. Giữ giả thiết đơn ánh và kết luận là đẳng thức. | [Showcase.lean](outputs/01/Showcase.lean) · [Giải thích phát biểu và lệnh dựng](outputs/01/RESPONSE.md) |
| 2. Rà bản nháp | Đọc `paper.tex`, `Draft.lean` và `Showcase.lean`. Ghi chiều đã có, chiều còn thiếu, kết quả tra Mathlib và phản ví dụ trên `Bool` vào `AUDIT.md`. | [AUDIT.md](outputs/02/AUDIT.md) |
| 3. Viết đủ lập luận | Từ bản rà soát, tạo `refactored.tex` và `BLUEPRINT.md`. Đối chiếu nhãn, phát biểu và bước dùng tính đơn ánh. | [refactored.tex](outputs/03/refactored.tex) · [BLUEPRINT.md](outputs/03/BLUEPRINT.md) |
| 4. Viết mã | Dùng thiết kế và chứng minh một chiều để tạo và dựng `Proof.lean`. Kiểm tra khai báo `image_inter_eq_matches_showcase` và hai dòng `#check`, `#print axioms`. | [Proof.lean](outputs/04/Proof.lean) |
| 5. Kiểm tra | Dựng và chạy lại `Proof.lean`. Đọc chữ ký, rà `sorry` và `admit`, rồi kiểm tra nội dung các tệp thực hành. Kết quả được trả về dưới dạng báo cáo. | [Lệnh và kết quả đã ghi](outputs/05/CHECK.md) |

Khi đọc `Proof.lean` cùng bản in, hãy đối chiếu bước dùng đơn ánh. Bản lưu thế `z` bằng `x` với `subst z`. Mã in trong sách gọi hai phần tử là `a`, `b` và dùng `hab.symm ▸ hb` để chuyển chứng minh `b ∈ t` thành `a ∈ t`. Cả hai khai báo kiểm tra đều có kiểu `ImageInterStatement α β`.

Ở lượt 2, có thể chạy khối lệnh trong [bản rà soát](outputs/02/AUDIT.md) để kiểm tra hai chữ ký Mathlib và phản ví dụ. Ở lượt 5, dùng [biên bản kiểm tra](outputs/05/CHECK.md) để đối chiếu kiểu `ImageInterStatement α β` của `image_inter_eq_matches_showcase` và danh sách tiên đề `[propext, Quot.sound]`.

Để kiểm tra toàn sách, lấy đầy đủ bộ đệm bằng `lake exe cache get`, rồi làm theo [các lệnh kiểm tra Lean và dựng PDF](../../../README.md#dựng-pdf).
