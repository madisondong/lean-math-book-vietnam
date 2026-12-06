# Thực hành Chương 26

Bài thực hành bắt đầu bằng [bản thảo `paper.tex`](paper.tex) và [chứng minh một chiều `Draft.lean`](Draft.lean). Bảy tệp trong [`outputs/`](outputs/) là bản đối chiếu đã biên tập từ một lượt chạy. Mỗi thư mục đánh số theo lượt tạo tệp. [Chương 26 trong PDF](../../../output/pdf/lean-math-vi.pdf#page=209) · [Nội dung các yêu cầu trong mã LaTeX](../../chapters/ch26.tex).

## Chuẩn bị từ một bản clone sạch

Dùng một thư mục mới. Cần Git, [elan](https://lean-lang.org/install/) và kết nối mạng để lấy các gói đã chốt. Các lệnh dùng cú pháp shell trên macOS, Linux hoặc WSL. Dùng `rg` (ripgrep) nếu muốn chạy lệnh tra định nghĩa trong chương.

```sh
git clone --branch dev --single-branch https://github.com/madisondong/lean-math-book-vietnam.git
cd lean-math-book-vietnam
lean --version
lake exe cache get Mathlib.Data.Set.Image
mkdir LeanBook/Ch26/Practice &&
  cp book/practice/ch26/paper.tex book/practice/ch26/Draft.lean \
    LeanBook/Ch26/Practice/
```

`lean --version` sẽ báo Lean 4.33.0 theo `lean-toolchain`. Lệnh lấy bộ đệm tải các tệp cần để dựng bài thực hành về ảnh của giao. Sau khi chuẩn bị, chọn một trong hai cách dưới đây. Mỗi cách bắt đầu với thư mục thực hành chỉ có `paper.tex` và `Draft.lean`. Nếu muốn thử cả hai, lưu kết quả của cách thứ nhất trước khi đặt lại thư mục. Các lệnh đều chạy từ gốc kho.

## Gửi lần lượt năm yêu cầu

Mở gốc kho cho công cụ có thể đọc tệp, viết mã và chạy lệnh. Gửi từng yêu cầu như in trong sách, rồi mở tệp vừa tạo trong `LeanBook/Ch26/Practice/` trước khi gửi yêu cầu tiếp theo. Dùng bảng dưới đây để tìm bản đối chiếu và biết lượt sau cần gì.

| Lượt | Tệp hay kết quả cần có | Bản đối chiếu |
| --- | --- | --- |
| 1. Viết phát biểu | Tạo `Showcase.lean` từ định lý trong `paper.tex`. Giữ giả thiết đơn ánh và kết luận là đẳng thức. | [Showcase.lean](outputs/01/Showcase.lean) · [Giải thích phát biểu và lệnh dựng](outputs/01/RESPONSE.md) |
| 2. Rà bản nháp | Đọc `paper.tex`, `Draft.lean` và `Showcase.lean`. Ghi chiều đã có, chiều còn thiếu, kết quả tra Mathlib và phản ví dụ trên `Bool` vào `AUDIT.md`. | [AUDIT.md](outputs/02/AUDIT.md) |
| 3. Viết đủ lập luận | Từ bản rà soát, tạo `refactored.tex` và `BLUEPRINT.md`. Đối chiếu nhãn, phát biểu và bước dùng tính đơn ánh. | [refactored.tex](outputs/03/refactored.tex) · [BLUEPRINT.md](outputs/03/BLUEPRINT.md) |
| 4. Viết mã | Dùng thiết kế và chứng minh một chiều để tạo và dựng `Proof.lean`. Kiểm tra khai báo `image_inter_eq_matches_showcase` và hai dòng `#check`, `#print axioms`. | [Proof.lean](outputs/04/Proof.lean) |
| 5. Kiểm tra | Dựng và chạy lại `Proof.lean`. Đọc chữ ký, rà `sorry` và `admit`, rồi kiểm tra nội dung các tệp thực hành. Kết quả được trả về dưới dạng báo cáo. | [Lệnh và kết quả đã ghi](outputs/05/CHECK.md) |

Khi đọc `Proof.lean` cùng bản in, hãy đối chiếu bước dùng đơn ánh. Bản lưu thế `z` bằng `x` với `subst z`. Mã in trong sách gọi hai phần tử là `a`, `b` và dùng `hab.symm ▸ hb` để chuyển chứng minh `b ∈ t` thành `a ∈ t`. Cả hai khai báo kiểm tra đều có kiểu `ImageInterStatement α β`.

## Dựng lại bộ đầu ra đã lưu

Chép các tệp cần cho bốn lượt đầu theo thứ tự. Sau mỗi lượt, dùng bảng trên để đối chiếu. `RESPONSE.md` và `CHECK.md` là bản ghi để đọc tại chỗ.

```sh
ch26_practice=LeanBook/Ch26/Practice
ch26_outputs=book/practice/ch26/outputs

# Lượt 1
cp "$ch26_outputs/01/Showcase.lean" "$ch26_practice/"
lake build +LeanBook.Ch26.Practice.Showcase

# Lượt 2
cp "$ch26_outputs/02/AUDIT.md" "$ch26_practice/"

# Lượt 3
cp "$ch26_outputs/03/refactored.tex" "$ch26_outputs/03/BLUEPRINT.md" "$ch26_practice/"

# Lượt 4
cp "$ch26_outputs/04/Proof.lean" "$ch26_practice/"
lake build +LeanBook.Ch26.Practice.Proof
```

Ở lượt 2, có thể chạy khối lệnh trong [bản rà soát](outputs/02/AUDIT.md) để kiểm tra hai chữ ký Mathlib và phản ví dụ. Ở lượt 5, chạy khối lệnh trong [biên bản kiểm tra](outputs/05/CHECK.md). Khối lệnh dựng và chạy lại chứng minh, rà `sorry` và `admit`, rồi kiểm tra các tệp có đổi sau lượt rà hay không. Lean sẽ in kiểu `ImageInterStatement α β` của `image_inter_eq_matches_showcase` và danh sách tiên đề `[propext, Quot.sound]`.

Để kiểm tra toàn sách, lấy đầy đủ bộ đệm bằng `lake exe cache get`, rồi làm theo [các lệnh kiểm tra Lean và dựng PDF](../../../README.md#dựng-pdf).
