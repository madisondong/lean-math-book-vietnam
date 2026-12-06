# Từ chứng minh trên giấy đến `Proof.lean`

Trong `LeanBook/Ch26/Practice/Proof.lean`, nhập hai mô-đun `LeanBook.Ch26.Practice.Draft` và `LeanBook.Ch26.Practice.Showcase`. Đặt các khai báo bên trong `namespace LeanBook.Ch26.Practice`.

1. Khai báo `image_inter_eq_of_injective` với `{α β : Type*}`, `f : α → β`, `hf : Function.Injective f` và `s t : Set α`. Kết luận là `f '' (s ∩ t) = f '' s ∩ f '' t`.
2. Dùng `refine Set.Subset.antisymm (image_inter_subset_draft f s t) ?_`. Đối số từ `Draft.lean` chứng minh chiều thuận. Dấu `?_` để lại đúng mục tiêu chiều ngược.
3. Với `y ∈ f '' s ∩ f '' t`, dùng `rintro` để lấy hai phần tử trong `refactored.tex` cùng các giả thiết `hxs : x ∈ s`, `hzt : z ∈ t`, `hx : f x = y` và `hz : f z = y`. Từ `hx.trans hz.symm` có `f x = f z`. Áp dụng `hf` để được `hxz : x = z`, rồi dùng `subst z` để thay `z` bằng `x`. Lúc này `hzt : x ∈ t`, nên `⟨x, ⟨hxs, hzt⟩, hx⟩` chứng minh `y ∈ f '' (s ∩ t)`.
4. Khai báo `image_inter_eq_matches_showcase (α β : Type*) : ImageInterStatement α β`. Dùng `unfold ImageInterStatement` rồi `intro f hf s t`, sau đó áp dụng `image_inter_eq_of_injective f hf s t`.

Thêm `#check image_inter_eq_matches_showcase` và `#print axioms image_inter_eq_matches_showcase` trước khi đóng không gian tên. Từ gốc kho, chạy `lake build +LeanBook.Ch26.Practice.Proof`.
