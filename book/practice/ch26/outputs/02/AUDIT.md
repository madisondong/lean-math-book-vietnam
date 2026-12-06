# Đối chiếu với định lý `thm:image_inter`

`ImageInterStatement α β` phát biểu rằng với mọi `f : α → β` đơn ánh và mọi `s t : Set α`, ta có `f '' (s ∩ t) = f '' s ∩ f '' t`. `image_inter_subset_draft` dùng cùng các kiểu, hàm và hai tập tùy ý, nhưng chỉ chứng minh chiều `f '' (s ∩ t) ⊆ f '' s ∩ f '' t`. Chiều này đúng với mọi `f` vì một phần tử của `s ∩ t` làm chứng cho cả hai ảnh.

Còn thiếu chiều `f '' s ∩ f '' t ⊆ f '' (s ∩ t)`. Hai chứng `x ∈ s` và `z ∈ t` cho cùng một giá trị ảnh, nên `Function.Injective f` cho `x = z`. Từ đó dùng một chứng thuộc `s ∩ t` rồi ghép hai chiều để được đẳng thức.

Trong bản Mathlib của kho, `Set.image_inter_subset f s t` có cùng giả thiết và kết luận như bản nháp. `Set.image_inter` nhận `H : Function.Injective f`, với `f`, `s`, `t` là tham số ẩn, và kết luận đúng đẳng thức trên. Đã kiểm tra cả hai kiểu bằng `#check`.

Với `f : Bool → Bool` hằng `true`, `s = {true}` và `t = {false}`, vế trái rỗng vì `s ∩ t = ∅`, còn vế phải bằng `{true}` vì cả hai ảnh đều bằng `{true}`. Kiểm tra Lean xác nhận hai vế khác nhau bằng cách lấy `true` làm phần tử của vế phải và loại khả năng nó thuộc vế trái.
