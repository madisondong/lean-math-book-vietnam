-- BEGIN: ch25-nota2
/-!
# Chọn một số tự nhiên lớn hơn

Mô-đun này dùng các định nghĩa và bổ đề có sẵn trong Lean.
-/

namespace LeanBook.Ch25

/-- Với mỗi số tự nhiên `n`, ta có thể chọn `n + 1` làm số lớn hơn. -/
theorem propietat_arquimediana : ∀ n : Nat, ∃ m : Nat, n < m :=
  fun n => ⟨n + 1, Nat.lt_succ_self n⟩

end LeanBook.Ch25
-- END: ch25-nota2
