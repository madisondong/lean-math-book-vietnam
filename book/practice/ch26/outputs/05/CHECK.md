# Lượt 5. Kiểm tra phát biểu đã chứng minh

Các lệnh dựng và kiểm tra đều hoàn thành thành công khi chạy từ thư mục gốc của kho sách.

```sh
lake build +LeanBook.Ch26.Practice.Proof
lake env lean -DwarningAsError=true LeanBook/Ch26/Practice/Proof.lean
```

Lệnh thứ hai in kiểu của định lý và các tiên đề dùng trong chứng minh.

```text
LeanBook.Ch26.Practice.image_inter_eq_matches_showcase.{u_1, u_2} (α : Type u_1) (β : Type u_2) :
  ImageInterStatement α β
'LeanBook.Ch26.Practice.image_inter_eq_matches_showcase' depends on axioms: [propext, Quot.sound]
```

Trong `paper.tex`, định lý `thm:image_inter` bắt đầu bằng giả thiết `f : α → β` đơn ánh, tương ứng với `Function.Injective f`. Dấu bằng trong `f '' (s ∩ t) = f '' s ∩ f '' t` diễn đạt đúng đẳng thức giữa hai tập trong đề.

Lệnh dưới đây tìm `sorry` và `admit` trong ba tệp Lean thực hành.

```sh
rg -n '\b(sorry|admit)\b' \
  LeanBook/Ch26/Practice/Draft.lean \
  LeanBook/Ch26/Practice/Showcase.lean \
  LeanBook/Ch26/Practice/Proof.lean
```

Lệnh không in dòng nào và trả mã thoát `1`, nghĩa là không tìm thấy hai từ này. Phép so sánh mã băm trước và sau lượt kiểm tra xác nhận các tệp thực hành giữ nguyên nội dung.
