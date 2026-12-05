-- Lời giải Chương 1

-- 1.1. Dùng tên đầy đủ để gọi định nghĩa ở ngoài khối.
-- BEGIN: ch01-old-1-solution
namespace Ottawa

def favoriteNumber : Nat := 8
def isCapital : Bool := true

end Ottawa

#eval Ottawa.favoriteNumber
-- END: ch01-old-1-solution

-- 1.2. Khai báo trực tiếp tên gồm bốn thành phần.
-- BEGIN: ch01-old-2-solution
def Book.Part.Section.item : Nat := 3
#eval Book.Part.Section.item
-- END: ch01-old-2-solution

-- 1.3. Lean thêm tiền tố `Foo.` của khối vào tên khai báo `Foo.baz`.
namespace Foo
  def bar : Nat := 1
  def Foo.baz : Nat := 2
end Foo

#check Foo.bar
-- BEGIN: ch01-old-3-solution
-- Dự đoán tên đầy đủ là Foo.Foo.baz.
#check Foo.Foo.baz
-- END: ch01-old-3-solution

-- 1.4. Lệnh đầu in kiểu Nat của biểu thức. Lệnh sau tính ra 3.
-- BEGIN: ch01-old-4-solution
#check (2 + 1)
#eval (2 + 1)

namespace Diagnostic
def n : Nat := 3
/-- error: `Diagnostic.n` has already been declared -/
#guard_msgs in
def n : Nat := 4
def next : Nat := 4
#eval n
#eval next
end Diagnostic
-- END: ch01-old-4-solution
