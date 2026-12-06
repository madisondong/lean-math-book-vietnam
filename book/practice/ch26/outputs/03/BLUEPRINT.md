# Từ bản nháp đến định lý Lean

Trong `Proof.lean`, nhập `LeanBook.Ch26.Practice.Draft` và `LeanBook.Ch26.Practice.Showcase`, rồi mở namespace `LeanBook.Ch26.Practice`.

1. Khai báo `image_inter_eq_of_injective` với `{α β : Type*}`, `f : α → β`, `hf : Function.Injective f` và `s t : Set α`. Kết luận là `f '' (s ∩ t) = f '' s ∩ f '' t`.
2. Dùng `Set.Subset.antisymm` để tách đẳng thức thành hai chiều. Chiều thuận là `image_inter_subset_draft f s t` từ `Draft.lean`.
3. Ở chiều ngược, lấy `y ∈ f '' s ∩ f '' t`. Tách hai thành phần để có `x ∈ s`, `z ∈ t`, `hx : f x = y` và `hz : f z = y`. Áp dụng `hf` cho `hx.trans hz.symm` để có `x = z`. Thay `z` bằng `x` trong giả thiết thuộc `t`, rồi dùng `x` cùng hai điều kiện thuộc `s`, `t` và `hx` để chứng minh `y ∈ f '' (s ∩ t)`.
4. Khai báo `image_inter_eq_matches_showcase (α β : Type*) : ImageInterStatement α β`. Mở định nghĩa `ImageInterStatement`, đưa `f`, giả thiết đơn ánh, `s` và `t` vào ngữ cảnh, rồi áp dụng `image_inter_eq_of_injective f hf s t`.
