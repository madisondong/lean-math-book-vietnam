# Hình thức hóa toán học với Lean 4

[Đọc cả cuốn](output/pdf/lean-math-vi.pdf) · [Đọc thử Chương 1](output/pdf/chuong-01.pdf)

Giáo trình tiếng Việt gồm 26 chương và ba phụ lục. Hai mươi bốn chương đầu theo sát [khóa Lean for Mathematics tại Dalhousie](https://www.mathstat.dal.ca/~selinger/4680/). Trong hai chương cuối, bạn cùng An đọc một dự án Lean rồi chuyển một chứng minh trên giấy thành mã Lean.

Sách có 124 bài tập kèm lời giải. Mục **Tra cứu hình minh họa** ở cuối sách sắp xếp 21 hình theo câu hỏi. Chẳng hạn, nếu muốn biết vì sao ảnh của hai tập rời nhau có thể giao nhau, bạn có thể chọn câu hỏi ấy để đến ngay phản ví dụ ở Chương 26.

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

Chạy `make check-ch26` để dựng lại và kiểm tra bộ đầu ra của cả năm lượt Chương 26. [Hướng dẫn từ một bản clone sạch](book/practice/ch26/README.md) ghi các công cụ cần cài, cách đọc kết quả tự động và cách tự gửi từng yêu cầu. Chạy `lake build +LeanBook.Ch26 +Solutions.Ch26` để dựng [ví dụ của sách](LeanBook/Ch26.lean) và [lời giải bài tập](Solutions/Ch26.lean).

## Dựng PDF

Cần Python 3 và TeX Live có LuaLaTeX, `latexmk`, `babel-vietnamese`, `fvextra`, `hypcap`, `tcolorbox`, cùng các phông Libertinus, Noto Sans Mono, FreeMono và STIX Two Math. Có thể dùng bản TeX Live đầy đủ.

```sh
make pdf
```

Lệnh này kiểm tra Lean, trích mã giữa hai dấu `BEGIN` và `END`, rồi dựng lần lượt `output/pdf/lean-math-vi.pdf` và `output/pdf/chuong-01.pdf`. Hai bản dùng chung nội dung ở `book/chapters/ch01.tex` và cách trình bày trong `book/leanbook.sty`. Bản Chương 1 lấy số chương và phụ lục từ bản toàn sách để bạn dễ tra cứu.

## Nguồn

Các chương dẫn đến bài giảng, ghi chép, bài tập và dự án tương ứng của Peter Selinger và Daniel Teixeira tại Dalhousie. Phần đặc tả Hex được chuyển thể từ mô-đun của Peter Selinger phát hành theo MIT. [Thông báo giấy phép](LICENSES/HexPath.txt).
