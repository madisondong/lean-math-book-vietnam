-- Bài tập Chương 1

-- 1.1. Tạo một khối `namespace` mang tên quê của bạn. Trong khối,
-- định nghĩa một hằng kiểu `Nat` và một hằng kiểu `Bool`. Sau `end`,
-- dùng `#eval` với tên đầy đủ của hằng kiểu `Nat`.

-- Viết mã ở đây.

-- 1.2. Dùng một lệnh `def` bên ngoài mọi khối `namespace` để định nghĩa
-- một hằng có tên đầy đủ gồm ít nhất bốn thành phần, cách nhau bằng
-- dấu chấm. Sau đó dùng `#eval` để tính giá trị của hằng đó.

-- Viết mã ở đây.

-- 1.3. Đọc khối dưới đây và ghi dự đoán về tên đầy đủ của `baz`
-- trong một chú thích. Dùng `#check` ở ngoài khối để kiểm tra.
-- Nếu kết quả khác dự đoán, hãy viết lại quy tắc đặt tên mà bạn suy ra.

-- BEGIN: exercise-nested
namespace Foo
  def bar : Nat := 1
  def Foo.baz : Nat := 2
end Foo
-- END: exercise-nested

-- Viết dự đoán và lệnh kiểm tra ở đây.

-- 1.4 (bài mở rộng). Dự đoán kết quả của #check (2 + 1) và #eval (2 + 1).
-- Dùng InfoView để đối chiếu. Thử khai báo một tên mới hai lần trong
-- cùng không gian tên, rồi đổi tên khai báo thứ hai và kiểm tra lại.
