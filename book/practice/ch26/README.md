# Thực hành Chương 26

Bài thực hành bắt đầu bằng [bản thảo `paper.tex`](paper.tex) và [chứng minh một chiều `Draft.lean`](Draft.lean). Các tệp trong [`outputs/`](outputs/) được lưu từ một lượt chạy để bạn đối chiếu ngay sau mỗi yêu cầu. [Chương 26 trong PDF](../../../output/pdf/lean-math-vi.pdf#page=209) · [Nội dung các yêu cầu trong mã LaTeX](../../chapters/ch26.tex).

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

`lean --version` sẽ báo Lean 4.33.0 theo `lean-toolchain`. Lệnh lấy bộ đệm chỉ lấy các mô-đun cần cho `Mathlib.Data.Set.Image`. Việc này đủ để dựng bài thực hành về ảnh của giao. Các lệnh ở phần còn lại đều chạy từ gốc kho.

## Gửi lần lượt năm yêu cầu

Mở gốc kho cho công cụ có thể đọc tệp, viết mã và chạy lệnh. Gửi từng yêu cầu như in trong sách, rồi mở tệp vừa tạo trong `LeanBook/Ch26/Practice/` trước khi gửi yêu cầu tiếp theo. Dùng bảng dưới đây để tìm bản đối chiếu và biết lượt sau cần gì.

| Lượt | Tệp hay kết quả cần có | Bản đối chiếu |
| --- | --- | --- |
| 1. Viết phát biểu | Tạo `Showcase.lean` từ định lý trong `paper.tex`. Giữ giả thiết đơn ánh và kết luận là đẳng thức. | [Showcase.lean](outputs/01/Showcase.lean) · [Giải thích phát biểu và lệnh dựng](outputs/01/RESPONSE.md) |
| 2. Rà bản nháp | Đọc `paper.tex`, `Draft.lean` và `Showcase.lean`. Lưu vào `AUDIT.md` chiều đã có, chiều còn thiếu và kết quả tra Mathlib. | [AUDIT.md](outputs/02/AUDIT.md) |
| 3. Viết đủ lập luận | Từ bản rà soát, tạo `refactored.tex` và `BLUEPRINT.md`. Đối chiếu nhãn, phát biểu và bước dùng tính đơn ánh. | [refactored.tex](outputs/03/refactored.tex) · [BLUEPRINT.md](outputs/03/BLUEPRINT.md) |
| 4. Viết mã | Dùng thiết kế và chứng minh một chiều để tạo và dựng `Proof.lean`. Tìm khai báo nối chứng minh mới với `ImageInterStatement`. | [Proof.lean](outputs/04/Proof.lean) |
| 5. Kiểm tra | Dựng và chạy lại `Proof.lean`. Đọc chữ ký, danh sách tiên đề và kết quả rà `sorry`, `admit`. Lượt này giữ nguyên các tệp trong thư mục thực hành. | [Lệnh và kết quả đã ghi](outputs/05/CHECK.md) |

Cách chia bước hoặc tên giả thiết có thể khác bản đối chiếu. Khi kiểm tra, hãy xem Lean có đọc được đúng mệnh đề đã chốt và chứng minh dùng những tiên đề nào.

## Dựng lại bộ đầu ra đã lưu

Để lặp lại lượt chạy đã lưu, bắt đầu từ thư mục thực hành chỉ có hai tệp khởi đầu. Chép các đầu ra theo thứ tự. Có thể dừng sau mỗi lượt để đọc tệp mới.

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

# Lượt 5
lake build +LeanBook.Ch26.Practice.Proof
lake env lean -DwarningAsError=true LeanBook/Ch26/Practice/Proof.lean
```

Lean sẽ in kiểu `ImageInterStatement α β` của `image_inter_eq_matches_showcase` và danh sách tiên đề `[propext, Quot.sound]`. Xem [biên bản lượt 5](outputs/05/CHECK.md) để đối chiếu cả kết quả rà tệp và hai chỗ trong đề toán tương ứng với giả thiết đơn ánh và dấu bằng.

Để kiểm tra toàn sách, lấy đầy đủ bộ đệm bằng `lake exe cache get`, rồi làm theo [các lệnh kiểm tra Lean và dựng PDF](../../../README.md#dựng-pdf).
