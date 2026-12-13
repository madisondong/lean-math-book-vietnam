# Báo cáo biên tập và bổ sung hình minh họa

## Bản biên tập toàn sách

Lời mở đầu đặt ra một câu hỏi mà An gặp lại ở Chương 26. Đề bài yêu cầu chứng minh hai tập bằng nhau, trong khi tệp Lean mới chứng minh được một chiều. Ngay ở Chương 1, người đọc có thể thử đọc cùng một phép tính theo hai cách. Đổi kiểu số trong `#eval (1 : Nat) - 2` thành `Int` làm thay đổi kết quả. Bài 21.5 cho thấy điều này có thể làm sai cả một đẳng thức quen thuộc.

Cả 26 chương và ba phụ lục đều giữ nguyên tên các khai báo Lean để bạn có thể tra lại trong mã. Phần giải thích đi từ điều cần chứng minh đến bước chọn giả thiết, bổ đề hoặc lệnh Lean. Chẳng hạn, ở Chương 18, người đọc thử chọn sai số sau khi đã chọn chỉ số. Qua đó có thể thấy vì sao một mốc dùng được cho mọi sai số là đòi hỏi mạnh hơn sự hội tụ.

### Những hình vẽ mới và lý do chọn

Mười hai hình được thêm vào sách. Hình về đường biên ở Chương 7 được vẽ lại và đánh số. Cùng với tám hình đã có, cả 21 hình đều tra được theo câu hỏi ở [cuối sách](book/backmatter/figures.tex).

| Vị trí | Hình giúp người đọc làm gì? |
| --- | --- |
| Chương 2 và 5 | Lần theo hai phép chiếu để lấy phần tử giữa của một bộ ba. Theo hai nhánh của `Or.elim` để thấy vì sao giả thiết bên trái lại cần `Or.inr` khi đổi thứ tự hai vế. |
| Chương 7 | Thử đặt một đĩa mở quanh một điểm trên đường tròn. Điểm ấy không thuộc đĩa mở ban đầu và cũng không nằm trong phần trong của phần bù. |
| Chương 10 và 24 | Đọc dãy Collatz từ trái sang phải rồi dựng chứng minh theo chiều ngược lại. Ở lần gặp sau, phân biệt ba bước tính từ 13 đến 10 với lượt kiểm tra thứ tư, khi ta biết có thể dừng. |
| Chương 12 | Theo dõi cách Lean tìm các thể hiện cho từng thành phần của cặp lồng nhau trước khi ghép chúng lại để in cả cặp. |
| Chương 16 và 18 | Chọn một điểm trên đồ thị nằm cao hơn mức đã cho. Với hai ước lượng về dãy số, tìm chỉ số đầu tiên từ đó cả hai ước lượng đều dùng được. |
| Chương 22 | Nhấc thử từng quân trên hai bàn Hex. Cả hai đường đều tối tiểu theo quan hệ bao hàm dù một đường dài hơn đường kia hai ô. |
| Chương 26 | So sánh ảnh của hai tập một phần tử qua hàm hằng và hàm đồng nhất. Hình bên trái chỉ ra vì sao chiều ngược cần thêm giả thiết. |
| Phụ lục A | Theo dõi bốn lần chia đôi đoạn để xấp xỉ căn bậc hai của 2. Chỉ cần so sánh các số hữu tỉ ngay cả khi chưa xây dựng xong tập số thực. |
| Phụ lục C | Đối chiếu từng đường trong mặt phẳng Fano với ba điểm đánh số như trong mã Lean. So sánh hai đường đi từ 10 về 1 để thấy vì sao chia đôi ngay lại tốn thêm một bước. |

### Đối chiếu tài liệu và mã

- Đối chiếu lịch học, bài giảng, tám bộ bài tập và ba dự án với trang khóa học Dalhousie. Có 44 tệp của khóa học được dẫn trong sách và có bản lưu để so sánh. Cả 44 tệp đều trùng khớp từng byte với bản công khai.
- Thay đường dẫn đã hỏng của sách [*Homotopy Type Theory*](https://homotopytypetheory.org/book/). Các liên kết đến tài liệu tham chiếu Lean dẫn tới bản 4.33.0. Đối chiếu lại số trang và mục của các bài giảng được dẫn bên dưới.
- Ở Phụ lục A, sửa tên hàm đọc số nhị phân thành `Pos.toNat`, phân biệt `Pos` với `Bin` và ghi rõ phần nào của dự án phải tự xây dựng. Ví dụ dùng Mathlib về hàm tử được tách khỏi yêu cầu của đề gốc.
- Ở Chương 26, ghi rõ những chỗ điều chỉnh quy trình trong hướng dẫn của Liehr, Muñoz-Lahoz và Taylor. Với bài toán của An, lượt đầu dùng để viết phát biểu, lượt ba gộp việc sửa bản thảo và lập kế hoạch chứng minh, lượt cuối dành cho kiểm tra.

### Rà lại 21 hình của bản 269 trang

Khi đọc từng hình, chúng tôi đối chiếu ký hiệu trong hình với đoạn văn dẫn vào hình và với mã Lean tương ứng. Cả 21 hình nay nằm cùng trang với lời dẫn đầu tiên. Từ mục tra cứu cuối sách, bấm vào câu hỏi hoặc số trang sẽ đưa người đọc đến đầu hình.

| Vị trí | Chi tiết đã sửa và lý do |
| --- | --- |
| Hình 2.1, 3.1 và 5.1 | Ghi rõ mỗi phép chiếu lấy thành phần nào, giá trị nào thuộc kiểu nào và vì sao nhánh có `hp : p` lại dùng `Or.inr` để chứng minh `q ∨ p`. |
| Hình 7.1 | Vẽ thêm một đĩa nhỏ quanh điểm trên biên để giải thích vì sao điểm ấy không nằm trong phần trong của phần bù. Bài tập Lean xét cùng hiện tượng với một nửa mặt phẳng. |
| Hình 10.1 và 24.1 | Tách chiều tính dãy khỏi chiều dựng chứng minh. Ghi số lượt còn lại ở mỗi lần gọi `below` để giải thích vì sao ba bước tính từ 13 đến 10 cần bốn lượt kiểm tra. |
| Hình 11.1, 11.2 và 12.1 | Cho cả hai mũi tên `p.1` và `p.2` xuất phát từ cặp `p`. Phân biệt hai đường lấy monoid với phép lấy kiểu nền. Trong cây tìm thể hiện `Printable`, ghi kiểu của từng thành phần để người đọc biết Lean dựa vào đâu mà chọn thể hiện. |
| Hình 16.1, 17.1 và 18.1 | Đánh dấu khoảng mở và hai cách chọn *x* theo *M*. Dùng phản ví dụ tại 0 để phân biệt một phát biểu sai với một chứng minh còn dở. Đặt hai mốc 4 và 8 trên đúng hàng của từng dãy. |
| Hình 22.1 và 22.2 | Đánh dấu hai biên của bàn Hex. Ghi cả số cạnh lẫn số đỉnh để giải thích tại sao hành trình có ba đỉnh mà `w.length` chỉ bằng 2. |
| Hình 25.1 và 26.1 | Đối chiếu từng mũi tên với khai báo phụ thuộc trong các tệp cấu hình của dự án và các gói. Với bài toán về ảnh của giao, nối từng tập một phần tử với ảnh của nó rồi giải thích bước viết lại giả thiết `hy`. |
| Hình A.1–A.3 | Nối phép hợp thành trong hình với `F.map_comp`, ghi phép so sánh ở mỗi lần chia đôi đoạn và đánh dấu cùng một hoành độ trên hai đồ thị của bài toán điểm bất động. Riêng Hình A.2, đã kiểm tra bốn phép so sánh số hữu tỉ bằng Lean. Việc xây dựng số thực từ các dãy Cauchy vẫn là bài tập của dự án. |
| Hình C.1 và C.2 | Đặt bảng bảy đường cạnh hình Fano để tra theo `fanoOn`. Ghi tên `playTen` và `playTenSlow` bên hai đường đi để người đọc đối chiếu từng bước với mã Lean. |

## Các đợt bổ sung trước

Đợt bổ sung đầu tiên tập trung vào chín chương và Phụ lục A của *Hình thức hóa toán học với Lean 4*. Những chỗ được chọn đều có một câu hỏi cụ thể mà ví dụ hoặc sơ đồ giúp trả lời. Chẳng hạn, một hành trình có thể nối hai đỉnh không kề nhau ra sao, và vì sao cùng một khai báo có thể qua kiểm tra tiên đề dù giả thiết của nó sai?

### Nguồn và cách đối chiếu

- **Lean Compact Course 2026, Florent Schaffhauser.** Đối chiếu cả năm buổi qua slide HTML, bản PDF và các tệp `.lean` tương ứng. Các hình về kiểu Π, kiểu Σ và ép kiểu trong thư mục `img/` được dùng để tìm cách minh họa. Hình trong sách được vẽ lại bằng TikZ trên các ví dụ của sách. [Mục lục khóa học](https://matematiflo.github.io/LeanCompactCourse2026/#contents).
- **From Paper to Proof, Michail Karatarakis, BGSMath.** Đối chiếu bốn bộ slide, ghi chú giảng dạy, mã trình diễn, bài tập và bản ghi hai lượt thử ở Buổi 3. Tài liệu nguồn dùng Lean và Mathlib 4.34.1. Mã đưa vào sách được viết và kiểm tra trong dự án Lean 4.33.0. [Kho nguồn BGSMath](https://github.com/mkaratarakis/from-paper-to-proof).

Số trang dưới đây là số thứ tự trang trong tệp PDF nguồn. Số in ở chân một số slide có thể khác. Buổi về phần tử nguyên tố và bất khả quy mang tên `Lecture5` trong mục lục và tên tệp của Lean Compact Course.

## Vị trí và lý do bổ sung

### Lean Compact Course 2026

| Vị trí trong sách | Nguồn đã đối chiếu | Nội dung và lý do đặt tại đây |
| --- | --- | --- |
| [Chương 3, kiểu hàm phụ thuộc](book/chapters/ch03.tex#L95) | Buổi 3, tr. 14, 17, `img/PiType.svg` | Sơ đồ Π dùng ngay hàm `f_fixed` của chương. Hai cột cho thấy `true` chọn kiểu `Nat` rồi trả `5`, còn `false` chọn `String` rồi trả `"Hi"`. Người đọc nhìn được vai trò của đối số trước khi gặp các ký hiệu Π tổng quát hơn. |
| [Chương 5, Khi cần biết dữ liệu đến từ vế nào](book/chapters/ch05.tex#L104) | Buổi 1, tr. 21, `LeanSyntax.lean` dòng 519–554. Buổi 2, tr. 12 | Hai giá trị `Sum` cùng chứa số `0` nhưng có thể phân biệt bằng nhánh trái và nhánh phải. Đặt cạnh ví dụ `Or` vừa học để người đọc thấy vì sao một phép tuyển dùng trong chứng minh không cung cấp nhánh dữ liệu để trả về `Bool`. |
| [Chương 11, cặp phụ thuộc và phép chiếu](book/chapters/ch11.tex#L9) | Buổi 3, tr. 9–12 và 16, `img/SigmaType.svg`, phép chiếu `pr₂` | Ba cột minh họa các danh sách Boolean dài 0, 1 và 2. Cặp được chọn gồm cả chỉ số và danh sách có độ dài tương ứng. Đoạn Lean cho thấy kiểu của `p.2` chứa `p.1`, điều mà một hình vẽ cặp thông thường dễ bỏ qua. |
| [Chương 11, Hai đường ép kiểu cho cùng một monoid](book/chapters/ch11.tex#L162) | Buổi 4, tr. 17 và 21–23, `AlgebraicStructures.lean` dòng 155–184, `img/CoercionGraph.svg` | Hình thoi cho thấy hai đường lấy phần monoid của một nhóm giao hoán. `rfl` kiểm tra bình đẳng theo định nghĩa của hai kết quả. Đường nét đứt dành cho `CoeSort` giúp phân biệt việc lấy kiểu nền với việc lấy cấu trúc cha. |
| [Chương 18, mốc của định nghĩa hội tụ](book/chapters/ch18.tex#L43) | Buổi 3, tr. 22, `ConvergentSequences.lean` dòng 18–31 | Bài dãy hằng từ một chỉ số trở đi đã có trong sách. Phần mới chứng minh thêm chiều ngược khi cùng một mốc `N` dùng được cho mọi sai số dương. Chọn sai số đúng bằng độ lệch tại một số hạng cho thấy hệ quả của việc đổi thứ tự lượng từ. |
| [Chương 20, Phần tử nguyên tố và phần tử bất khả quy](book/chapters/ch20.tex#L184) | Buổi 5, tr. 4–14 và 16, `PrimeImpliesIrred.lean` và `PrimeImpliesIrred_sol.lean` | Phần chứng minh chỉ ra chỗ cần luật giản ước. Phản ví dụ dùng monoid các lũy thừa có số mũ bằng 0 hoặc ít nhất 2, nên có thể thấy ngay vì sao t² bất khả quy mà không nguyên tố. Đặt sau phần monoid để đối chiếu định nghĩa của khóa học với `Prime` có điều kiện khác 0 trong Mathlib và với giả thiết cho chiều đảo. |

### From Paper to Proof

| Vị trí trong sách | Nguồn đã đối chiếu | Nội dung và lý do đặt tại đây |
| --- | --- | --- |
| [Chương 16, Kiểm tra trường hợp mẫu số bằng 0](book/chapters/ch16.tex#L81) | Buổi 2, tr. 18–19 và 26, `Session2.lean` và `Demo2.lean`. Buổi 3, lượt 1, bài 4, `Task4.lean` và `log4.md` | Lean tính trường hợp mẫu bằng 0, bác bỏ phát biểu thiếu giả thiết, rồi chứng minh phiên bản có điều kiện `b ≠ 0`. Đặt ngay sau khử mẫu để người đọc xét miền áp dụng trước khi chọn lệnh. |
| [Chương 17, tra bổ đề cho căn bậc hai](book/chapters/ch17.tex#L46) | Buổi 1, tr. 28, `Session1.lean` (`sqrt_fixed`) và `Demo1.lean` | Thêm phản ví dụ x = −1 cho phát biểu không có điều kiện và dùng `Real.sq_sqrt` khi 0 ≤ x. Bản dựng in kết quả của lần dùng `exact?` sau khi thêm điều kiện, để người đọc thấy bổ đề áp dụng được. |
| [Chương 17, Đọc phát biểu trước khi kiểm tra chứng minh](book/chapters/ch17.tex#L98) | Buổi 2, tr. 35. Buổi 3, tr. 12–13, 22–23 và 57–58, `Session3.lean` (`conditional`, `conditional_fix`) | `Known` bỏ sót điều kiện 0 < n trong mệnh đề về số liền trước. Mã chứng minh `¬ Known` và chứng minh mệnh đề đã sửa `KnownFixed`. Sơ đồ chỉ thời điểm cần quay lại đọc phát biểu và thời điểm dùng `#print axioms`. Ví dụ cho thấy giả thiết cục bộ không thuộc danh sách tiên đề phụ thuộc. |
| [Chương 21, Khi hai phần tử lũy linh giao hoán](book/chapters/ch21.tex#L51) | Buổi 4, tr. 17–18 và bài 3.9 trong `Exercises4.lean` | Đọc `Commute.isNilpotent_add` để tìm đúng giả thiết cần truyền. Phản ví dụ ma trận 2 × 2 giải thích bằng phép nhân cụ thể vì sao điều kiện giao hoán có ý nghĩa. Phần này nối ví dụ vành giao hoán của chương với cách tra bổ đề tổng quát hơn. |
| [Chương 22, Đếm cạnh và đếm đỉnh trong một hành trình](book/chapters/ch22.tex#L30) | Buổi 4, tr. 14 và bài 1.6 trong `Exercises4.lean` | Sau khi đọc định nghĩa đường thắng Hex, người đọc thử đếm trên đồ thị bốn đỉnh. Lean kiểm tra hành trình 0, 1, 2 có hai cạnh và cho danh sách ba đỉnh. Hai phép đọc này được dùng ngay trong mô hình bàn Hex. |
| [Phụ lục A, Dự án 2, Phạm trù, đẳng cấu và hàm tử](book/appendices/projects.tex#L107) | Buổi 4, tr. 19 và bài 4.3, 4.5 trong `Exercises4.lean` | Sơ đồ hai hàng theo dõi từng nguồn và đích. Mã đặt cạnh nhau thứ tự tính `g (f x)` trong phạm trù các kiểu và luật `F.map_comp` tổng quát. Đây là thao tác người đọc cần ngay khi triển khai dự án phạm trù. |
| [Phụ lục A, Dự án 3, Một dự án mẫu về điểm bất động](book/appendices/projects.tex#L256) | Buổi 4, tr. 6–11 và 21, `Session4.lean`, `MyTheorem.lean` | Một định lý đủ ngắn để làm trọn quy trình. Hai phản ví dụ Lean kiểm tra vai trò của liên tục và của điều kiện gửi khoảng vào chính nó. Hai đồ thị chỉ ra hoành độ chung của giao điểm `f(x) = x` và điểm cắt trục hoành của `g(x) = f(x) - x`. Phần cuối dùng định lý giá trị trung gian trong Mathlib để giải giả thiết `IVT` và in danh sách tiên đề của định lý hoàn chỉnh. |

## Nội dung đã đối chiếu và giữ ở vị trí hiện có

- Cú pháp cơ bản, kiểu tích, hàm curry, suy diễn tự nhiên và các lệnh chứng minh nhập môn của Lean Compact Course có ví dụ tương ứng ở Chương 1–10 và 13–16. Phần về bản ghi, monoid và nhóm của Buổi 4 đã có ở Chương 11–12. Các buổi này cung cấp sơ đồ và ví dụ bổ sung ở những chỗ ghi trong bảng.
- Bản hướng dẫn cài đặt BGSMath trùng với Chương 1 và Phụ lục B. Tổng số lẻ đã có ở Chương 17, còn ví dụ `x + 1/x ≥ 2` đã có trong bài tập Chương 16. Tra cứu về giới hạn, đạo hàm và iđêan tối đại được giữ trong Chương 18 và 21 của sách.
- Kho bản ghi BGSMath có bảy bài chứng minh được và một bài bị bác bỏ bằng Lean. Slide minh họa lỗi `linarith` ở Buổi 3, tr. 27, mô tả một lần thử đã thay đổi để dạy cách đọc lỗi. Nó không phải một lần thất bại trong hai lượt được lưu. Ví dụ sửa giả thiết ở tr. 33 cũng là tình huống minh họa. Phần thêm vào sách dựa trên các phát biểu và kết quả cụ thể này. [Bảng kết quả hai lượt thử](https://github.com/mkaratarakis/from-paper-to-proof/tree/main/notes/session3-agent-run).

## Rà lại bản PDF 171 trang

- Ở Chương 3 và 11, sửa hướng và đích của mũi tên để hình Π chỉ giá trị mà hàm trả về, còn hình Σ chỉ chỉ số của cặp đã chọn. Ví dụ `BoolList` và phép chiếu được đặt liền nhau, rồi mới đến đoạn mã chuyển qua lại với kiểu con. Hình ép kiểu ghi `M ↦ M.carrier` trên mũi tên lấy kiểu nền.
- Ở Chương 17, sơ đồ cho thấy khi nào cần đối chiếu lại phát biểu và cách ghi nhận một bước còn vướng. Lần tra bổ đề thành công trong ví dụ căn bậc hai được in từ kết quả thực tế của Lean 4.33.0. Nhật ký của BGSMath vẫn được dẫn riêng cho phản ví dụ mẫu số bằng 0 ở Chương 16.
- Ở Chương 22, đưa hình đếm cạnh vào giữa định nghĩa đường thắng và đoạn mã mô hình hóa, rồi kiểm tra cả số cạnh lẫn danh sách đỉnh. Ở Phụ lục A, đặt hình hợp thành ngay sau khi giải thích tác động của hàm tử lên cấu xạ. Chú thích hình điểm bất động ghi rõ tọa độ của hai điểm có cùng hoành độ.

## Bài tập luyện thêm

Các bài dưới đây có đề trong `Exercises/` và lời giải trong `Solutions/`. Sách in lời giải ngay sau mỗi đề để người đọc có thể đối chiếu lập luận với mã Lean.

| Vị trí trong sách | Nguồn | Nội dung luyện tập |
| --- | --- | --- |
| [Bài 3.4](book/chapters/ch03.tex#L206) | Lean Compact Course, Buổi 3, tr. 15 | Viết `zero-tuple` bằng `List.replicate` và chứng minh danh sách có đúng độ dài của đối số. |
| [Bài 5.4](book/chapters/ch05.tex#L200) | Lean Compact Course, Buổi 1, `LeanSyntax.lean`, bài 3–4 về kiểu tổng | Viết hàm nhận ra vế trái và thử cả hai hàm đọc nhãn trên cùng một giá trị vế phải. |
| [Bài 11.7](book/chapters/ch11.tex#L335) | Lean Compact Course, Buổi 3, tr. 18 | Chuyển qua lại giữa kiểu con của danh sách và `Vec` của Chương 10, rồi chứng minh hai phép chuyển là nghịch đảo của nhau. |
| [Bài 11.8](book/chapters/ch11.tex#L376) | Lean Compact Course, Buổi 4, `AlgebraicStructures.lean`, bài 4 | Dựng lại nửa nhóm từ các trường của monoid và kiểm tra bằng `rfl` với phép chiếu Lean sinh ra. |
| [Bài 16.8](book/chapters/ch16.tex#L280) | From Paper to Proof, Buổi 2, `Exercises2.lean`, câu 3.4 | Bác bỏ phát biểu sai về `1/x` trên khoảng mở `(0,1)`, đổi thứ tự lượng từ và dựng giá trị làm chứng cho phát biểu đúng. |
| [Bài 17.5](book/chapters/ch17.tex#L226) | From Paper to Proof, Buổi 3, `Exercises3.lean`, câu 2.7 | Phát hiện hai giả thiết mâu thuẫn trong `a2_7`, chứng minh lại theo đề toán và đọc kết quả `#print axioms`. |
| [Bài 20.4](book/chapters/ch20.tex#L351) | Lean Compact Course, Buổi 5, tr. 14 | Dùng `GCDMonoid` của Mathlib để chứng minh chiều từ bất khả quy đến nguyên tố, bằng cách xét ước chung lớn nhất. |
| [Bài 21.7](book/chapters/ch21.tex#L420) | From Paper to Proof, Buổi 4, `Exercises4.lean`, câu 3.13 và mở rộng từ câu 3.9 | Chọn số mũ làm chứng cho tính lũy linh, rồi tính số mũ của tổng trong trường hợp hai bình phương bằng 0 và hai phần tử giao hoán. |
| [Bài 22.5](book/chapters/ch22.tex#L315) | From Paper to Proof, Buổi 4, `Exercises4.lean`, câu 1.7 và phần mở rộng | Kiểm tra cạnh khép vòng trên `Fin 4`, dựng hành trình qua đỉnh 3, rồi kiểm tra số cạnh và danh sách đỉnh. |
| [Bài A.1](book/appendices/projects.tex#L150) | From Paper to Proof, Buổi 4, `Exercises4.lean`, câu 4.11 | Dựng ảnh của một đẳng cấu bằng hai cấu xạ và chứng minh hai luật nghịch đảo. |
| [Bài A.2](book/appendices/projects.tex#L322) | From Paper to Proof, Buổi 4, `MyTheorem.lean`, mục Tests | Thử định lý điểm bất động với hàm hằng bằng 0 và kiểm tra điều gì xảy ra khi loại hai đầu mút. |

## Rà lại 11 bài tập trong bản 176 trang

- Ở các bài 3.4, 11.8 và 20.4, ghi rõ những điểm đã điều chỉnh khi chọn bài từ Lean Compact Course. Bài `zero-tuple` dùng `List.replicate` cho phần đề gốc dựng bằng đệ quy. Nửa nhóm của sách có thêm trường `nonempty`. Bài chiều đảo dùng `GCDMonoid` của Mathlib trên monoid có 0.
- Ở các bài 16.8 và 17.5, giữ phát biểu từ From Paper to Proof để người đọc tự nhận ra thứ tự lượng từ sai và các giả thiết không thể cùng đúng. Lời giải nêu phát biểu đã sửa, giải thích từng điều kiện cần dùng và đối chiếu kết quả `#print axioms` với chữ ký định lý.
- Bổ sung các bước suy luận trong hai chiều chuyển đổi của Bài 11.7, hai trường hợp chia hết của Bài 20.4, phép khai triển ở Bài 21.7 và phép tính các cạnh ở Bài 22.5. Ở Phụ lục A, viết ra cả hai hợp thành của đẳng cấu và chỉ rõ mâu thuẫn khi tìm điểm bất động của hàm hằng bằng 0 trong khoảng mở.

## Rà lời giải của 108 bài cũ trong bản 230 trang

- Bài 7.7 có thêm cách dựng tập mở trong mặt phẳng cho câu (h) của Homework 3. Mã Lean kiểm tra phản ví dụ hữu hạn, còn phần dựng tập mở từ các khoảng bị bỏ trong tập Cantor có chứng minh trong sách.
- Ở bài 11.4, mã dùng phép hội tự khai báo theo Homework 5. Lời giải bài 11.5 ghi rõ hai phép giản ước dùng để suy ra đơn vị phải và nghịch đảo phải.
- Bài 20.1 đối chiếu câu 2f của Homework 8 bằng phản ví dụ trên nhóm số nguyên. Bài 21.1 chứng minh riêng hai chiều bằng công thức hạng và số chiều. Ở bài 21.5, phản ví dụ với phép trừ trên `Nat` cho thấy điều kiện `n ≤ m` vẫn chưa đủ cho công thức cũ.

## Lời mở đầu và hai chương mới

- [Lời mở đầu](book/frontmatter/preface.tex) giải thích cách Lean kiểm tra một chứng minh và hướng dẫn đọc sách cùng các tệp thực hành. [Hướng dẫn alphaXiv](https://www.alphaxiv.org/guides/lean) · [Bài Nature của Kaia Glickman](https://www.nature.com/articles/d41586-026-03876-5)
- [Chương 25](book/chapters/ch25.tex) theo An từ lúc mở kho mã đến khi dựng lại định lý trong `Nota2.lean`. Hai lỗi nhập mô-đun giúp phân biệt nơi khai báo định lý với nơi Lake lưu tệp đã biên dịch. Dự án `quadern` cho thấy một cách khác để chọn mô-đun khi dựng thư viện. [Bài viết của Joaquim Puig](https://web.mat.upc.edu/joaquim.puig/posts/anatomia_dun_projecte_en_lean/)
- [Chương 26](book/chapters/ch26.tex) tiếp câu chuyện bằng định lý về ảnh của giao. Năm yêu cầu mẫu dẫn từ bản thảo đến phát biểu Lean, bản rà soát, lập luận đầy đủ, chứng minh và kết quả kiểm tra. Hai mô-đun Lean cho phép người đọc dựng lại bước đối chiếu giữa phát biểu và chứng minh. [Hướng dẫn của Liehr, Muñoz-Lahoz và Taylor](https://functionalanalysismadrid.com/lean_guide.pdf)

## Thử lại các yêu cầu mẫu ở Chương 25–26

Lần thử theo bản PDF 253 trang cho thấy lượt kiểm tra Chương 26 gọi cả đích lời giải của sách lẫn khai báo `image_inter_eq_matches_showcase`. Bản sao thực hành chưa có đích lời giải, và lượt viết mã trước đó chưa giao tạo khai báo này. Bản sửa dùng [bản thảo](book/practice/ch26/paper.tex) và [mã khởi đầu](book/practice/ch26/Draft.lean) trong một thư mục riêng và ghi tên tệp cần lưu ở mỗi lượt. [Hướng dẫn từ bản clone sạch](book/practice/ch26/README.md).

| Yêu cầu | Kết quả khi thử |
| --- | --- |
| Chương 25 | `lean --version` khớp 4.33.0. Dòng nhập dẫn từ tệp chương đến `Nota2.lean`, và commit `Cli` khớp trường `rev` trong manifest. |
| Chương 26, lượt 1 | Tạo và dựng riêng `Showcase.lean`. Phát biểu giữ tính đơn ánh và đẳng thức về ảnh. |
| Chương 26, lượt 2 | Lưu `AUDIT.md`. Kiểm tra chữ ký hai bổ đề Mathlib và cho Lean kiểm tra phản ví dụ hàm hằng trên `Bool`. |
| Chương 26, lượt 3 | Tạo `refactored.tex` và `BLUEPRINT.md`. Phần định lý, kể cả nhãn, giữ nguyên trong bản viết lại. |
| Chương 26, lượt 4 | Bản thiết kế do lượt 3 tạo chia công việc thành bốn bước. Lượt 4 dùng đủ các bước đó để dựng `Proof.lean` và khai báo nối chứng minh với phát biểu. |
| Chương 26, lượt 5 | Chạy lại `Proof.lean` với cảnh báo được tính thành lỗi. Lean in kiểu `ImageInterStatement α β` và danh sách tiên đề `[propext, Quot.sound]`. Các tệp thực hành giữ nguyên sau lượt rà. |

[Bộ tệp đối chiếu Chương 26](book/practice/ch26/outputs/) lưu phát biểu, bản rà soát, bản thảo viết lại, sơ đồ chứng minh, mã Lean và biên bản kiểm tra. Các thư mục đánh số theo lượt chỉ chứa tệp mới của lượt đó. Lượt 5 lưu kết quả thực hiện ở `CHECK.md`, bên ngoài thư mục thực hành.

Đã thử hai cách trong hướng dẫn trên một bản clone của bản chuẩn bị đẩy lên `dev`. Lake tạo `.lake` từ đầu, tải các gói đã chốt và giải nén mô-đun cần thiết từ bộ đệm Mathlib của máy. Khi gửi lại năm yêu cầu, Lean dựng thành công `Proof.lean` do lượt 4 tạo. Sau khi đặt lại thư mục thực hành về hai tệp khởi đầu, chạy nguyên khối lệnh dựng lại bộ mẫu cũng thành công. Cả hai lần đều in kiểu `ImageInterStatement α β` và tiên đề `[propext, Quot.sound]`.

Lần rà tiếp theo đối chiếu cả bảy tệp với năm yêu cầu ở trang 210–214 của bản PDF 253 trang. Bản rà soát có lệnh kiểm tra phản ví dụ trên `Bool`. Bản thiết kế dùng đúng tên giả thiết trong `Proof.lean`, và sách chỉ ra chỗ `subst z` tương ứng với phép chuyển chứng minh thuộc tập trong bản in. Trong một clone mới, các lệnh của hướng dẫn dựng thành công cả hai mô-đun thực hành. Khối lệnh ở lượt 5 in đúng chữ ký và tiên đề, rà ba tệp Lean và cho cùng kết quả `cksum` trước và sau.

Lệnh `make check-ch26` dựng và kiểm tra cả năm lượt từ bộ mẫu. Đã chạy lệnh trong clone sạch của bản chuẩn bị đẩy lên `dev`, với bộ đệm Mathlib dành cho `Mathlib.Data.Set.Image`. Lệnh lưu nhật ký và `refactored.pdf` trong một thư mục riêng dưới `build/`. Trong lần thử kế tiếp, bản ghi `CHECK.md` được sửa tạm để lệch danh sách tiên đề. Lệnh báo lỗi ở lượt 5, còn tệp thử đặt trong `LeanBook/Ch26/Practice/` và kết quả lần chạy đầu giữ nguyên.

## Kiểm tra bản dựng

- `make check` hoàn tất 2.621 tác vụ với tùy chọn coi cảnh báo của Lean là lỗi. `make check-ch26` kiểm tra thành công cả năm lượt, kể cả phản ví dụ trên `Bool` và bước đối chiếu các tiên đề.
- `make pdf` trích 375 đoạn mã và 78 phần kết quả trực tiếp từ dự án. Cả hai bản PDF đều dùng cùng tệp Chương 1. Có thể dựng sách mà không cần tải riêng hai kho tài liệu giảng dạy.
- [Bản toàn sách](output/pdf/lean-math-vi.pdf) có 271 trang, gồm lời mở đầu, 26 chương và ba phụ lục. Đã đối chiếu số của 124 bài tập với từng lời giải. Chương 25 và 26 nằm ở trang 214–230, tính từ trang đầu của tệp PDF. [Bản đọc thử](output/pdf/chuong-01.pdf) có 8 trang với bốn bài tập và lời giải.
- Đã kiểm tra 110 địa chỉ web khác nhau trong hai bản PDF, kiểm tra đích đến của các liên kết nội bộ và đối chiếu từng mục trong bảng tra hình với hình tương ứng. Các số trang nêu trong phần lịch sử biên tập ở trên thuộc các bản cũ.
