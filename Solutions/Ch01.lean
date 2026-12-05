-- Lời giải Chương 1

-- 1.1. Dùng tên đầy đủ để gọi định nghĩa ở ngoài khối.
namespace Ottawa

def favoriteNumber : Nat := 8
def isCapital : Bool := true

end Ottawa

#eval Ottawa.favoriteNumber

-- 1.2. Khai báo trực tiếp tên gồm bốn thành phần.
def Book.Part.Section.item : Nat := 3
#eval Book.Part.Section.item

-- 1.3. Lean thêm tiền tố `Foo.` của khối vào tên khai báo `Foo.baz`.
namespace Foo
  def bar : Nat := 1
  def Foo.baz : Nat := 2
end Foo

#check Foo.bar
#check Foo.Foo.baz

-- 1.4. Lệnh đầu in kiểu Nat của biểu thức. Lệnh sau tính ra 3.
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
