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
