# Hình thức hóa toán học với Lean 4

Giáo trình tiếng Việt gồm 26 chương. Hai mươi bốn chương đầu theo tiến trình của khóa Lean for Mathematics tại Dalhousie. Hai chương cuối hướng dẫn đọc một dự án Lean và tự động hình thức hóa. Mỗi chương có ví dụ, bài tập và lời giải đi kèm. [Khóa học tại Dalhousie](https://www.mathstat.dal.ca/~selinger/4680/) · [Đọc bản PDF toàn sách](output/pdf/lean-math-vi.pdf).

## Đọc và kiểm tra mã

Cài Lean qua [elan](https://lean-lang.org/install/), rồi mở thư mục dự án trong VS Code có tiện ích Lean 4. Dự án chốt Lean 4.33.0 và một commit Mathlib trong `lean-toolchain`, `lakefile.toml` và `lake-manifest.json`.

```sh
lake exe cache get
make check
```

- `LeanBook/ChNN.lean` chứa ví dụ của chương.
- `Exercises/ChNN.lean` chứa đề bài và mã để bắt đầu.
- `Solutions/ChNN.lean` chứa lời giải Lean theo chương. Các tệp `Solutions/Homework*.lean` đi kèm phụ lục khảo sát Homework 4–5.
- `Demos/` chứa phần thực hành về tính toán. `lake exe collatz_bench` chạy phép so sánh trên cùng cận và số lượt với hai bộ kiểm tra Collatz.

`make check` kiểm tra các mô-đun của sách và bản demo với cảnh báo Lean được tính thành lỗi. Các mệnh đề kiểm tra Collatz đều có cận hữu hạn. Ví dụ native ghi rõ tiên đề bổ sung trong kết quả `#print axioms`.

Để làm theo Chương 25, bắt đầu từ [tệp chương](LeanBook/Ch25.lean) rồi lần theo dòng `import` tới [tệp Nota2](LeanBook/Ch25/Nota2.lean) chứa định lý. Dựng mô-đun bằng `lake build +LeanBook.Ch25`.

Để thử năm yêu cầu ở Chương 26, dùng một bản sao của kho và chạy lệnh dưới đây từ thư mục gốc sau khi lấy cache Mathlib. Thư mục thực hành bắt đầu với [bản thảo LaTeX](book/practice/ch26/paper.tex) và [chứng minh Lean một chiều](book/practice/ch26/Draft.lean). Mở thư mục gốc cho công cụ đọc và gửi từng yêu cầu trong sách theo thứ tự.

```sh
mkdir LeanBook/Ch26/Practice &&
  cp book/practice/ch26/paper.tex book/practice/ch26/Draft.lean \
    LeanBook/Ch26/Practice/
```

Sau khi làm thử, đối chiếu với [phát biểu](LeanBook/Ch26/Showcase.lean) và [chứng minh của sách](LeanBook/Ch26.lean). Chạy `lake build +LeanBook.Ch26 +Solutions.Ch26` để dựng ví dụ và [lời giải bài tập](Solutions/Ch26.lean).

## Dựng PDF

Cần Python 3 và TeX Live có LuaLaTeX, `latexmk`, `babel-vietnamese`, `fvextra`, `tcolorbox`, cùng các phông Libertinus, Noto Sans Mono, FreeMono và STIX Two Math. Có thể dùng bản TeX Live đầy đủ.

```sh
make pdf
```

Lệnh này kiểm tra Lean, trích mã theo dấu `BEGIN` và `END` rồi dựng `output/pdf/lean-math-vi.pdf`. `book/main.tex` tập hợp các chương và phụ lục. `book/leanbook.sty` giữ định kiểu dùng chung.

## Nguồn

Các chương dẫn đến bài giảng, ghi chép, bài tập và dự án tương ứng của Peter Selinger và Daniel Teixeira tại Dalhousie. Phần đặc tả Hex được chuyển thể từ mô-đun của Peter Selinger phát hành theo MIT. [Thông báo giấy phép](LICENSES/HexPath.txt).
