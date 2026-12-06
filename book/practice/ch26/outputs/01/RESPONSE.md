# Lượt 1. Viết phát biểu

Tệp [Showcase.lean](Showcase.lean) ghi phát biểu của định lý `thm:image_inter` trong [bản thảo](../../paper.tex). Sau khi đặt tệp vào `LeanBook/Ch26/Practice/` theo [hướng dẫn thực hành](../../README.md), có thể chạy lại lệnh dựng sau từ gốc kho.

```sh
lake build +LeanBook.Ch26.Practice.Showcase
```

Lệnh dựng hoàn tất thành công với Lean 4.33.0.

- `∀ f : α → β` xét mọi hàm từ `α` vào `β`. Giả thiết `Function.Injective f` nói rằng hai phần tử có cùng ảnh qua `f` thì bằng nhau.
- `∀ s t : Set α` xét mọi cặp tập con của `α`.
- `f '' s` là ảnh `f(s)` trong bản thảo. Dấu bằng trong `f '' (s ∩ t) = f '' s ∩ f '' t` giữ nguyên kết luận về ảnh của giao.
