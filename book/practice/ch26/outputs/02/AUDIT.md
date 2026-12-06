# Lượt 2. Rà bản nháp và tra Mathlib

## Phần đã có và phần còn thiếu

Định lý `thm:image_inter` trong `paper.tex` yêu cầu đẳng thức `f '' (s ∩ t) = f '' s ∩ f '' t` với mọi hàm đơn ánh `f : α → β` và mọi cặp tập con `s t : Set α`. `Showcase.lean` giữ các điều kiện ấy trong `ImageInterStatement α β`.

`image_inter_subset_draft` trong `Draft.lean` đã chứng minh chiều `f '' (s ∩ t) ⊆ f '' s ∩ f '' t` cho mọi hàm `f`. Nếu `y` thuộc ảnh của giao, cùng một phần tử `x ∈ s ∩ t` với `f x = y` làm chứng rằng `y` thuộc cả hai ảnh.

Cần bổ sung chiều ngược. Nếu `y ∈ f '' s ∩ f '' t`, có `x ∈ s` và `z ∈ t` sao cho `f x = y` và `f z = y`. Tính đơn ánh cho `x = z`, nên `x ∈ s ∩ t`. Dùng `x` làm chứng cho `y ∈ f '' (s ∩ t)`.

## Kết quả tra Mathlib

Hai bổ đề nằm trong `Mathlib/Data/Set/Image.lean` của phiên bản đã chốt. `Set.image_inter_subset f s t` cho chiều thuận với mọi `f`. Với `Set.image_inter hf`, Lean suy ra các tham số ẩn (implicit parameters) `f`, `s`, `t` từ kiểu của `hf` và đẳng thức cần chứng minh. Bổ đề này cho cả đẳng thức. Trong bài thực hành, ta dùng lại chiều thuận của bản nháp và viết riêng chiều ngược để chỉ rõ giả thiết đơn ánh được áp dụng ở đâu.

## Kiểm tra phản ví dụ trên `Bool`

Lấy `f` là hàm hằng `true`, `s = {true}` và `t = {false}`. Giao `s ∩ t` rỗng nên ảnh của nó rỗng. Hai ảnh `f '' s` và `f '' t` đều bằng `{true}`, nên giao của chúng chứa `true`. Chiều ngược vì thế sai với hàm này.

Sau khi lấy bộ đệm Mathlib theo hướng dẫn, chạy khối sau từ gốc kho. Hai dòng `#check` đầu in chữ ký của các bổ đề. Định lý bên dưới chứng minh hai vế khác nhau bằng cách loại khả năng `true` thuộc ảnh của giao. Dòng cuối in phát biểu của phản ví dụ. Lean đọc mã từ đầu vào chuẩn. Trong thư mục thực hành, đầu ra của lượt này là tệp `AUDIT.md`.

```sh
lake env lean -DwarningAsError=true --stdin <<'LEAN'
import Mathlib.Data.Set.Image

#check @Set.image_inter_subset
#check @Set.image_inter

private def constTrue (_ : Bool) : Bool := true

theorem const_true_image_inter_ne :
    constTrue '' (({true} : Set Bool) ∩ {false}) ≠
      constTrue '' {true} ∩ constTrue '' {false} := by
  intro h
  have hy : true ∈ constTrue '' {true} ∩ constTrue '' {false} :=
    ⟨⟨true, rfl, rfl⟩, ⟨false, rfl, rfl⟩⟩
  rw [← h] at hy
  obtain ⟨x, hx, _⟩ := hy
  have hxt : x = true := hx.1
  have hxf : x = false := hx.2
  exact Bool.noConfusion (hxt.symm.trans hxf)

#check const_true_image_inter_ne
LEAN
```
