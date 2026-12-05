import LeanBook.Ch09

namespace Solutions.Ch09

open LeanBook.Ch09

-- BEGIN: ch09-old-1-solution
theorem zero_add : ∀ n : N, add N.zero n = n
  | .zero => rfl
  | .succ n => congrArg N.succ (zero_add n)
-- END: ch09-old-1-solution

-- BEGIN: ch09-old-2-solution
theorem length_append_in_order {α : Type} (xs ys : L α) :
    length (append xs ys) = length xs + length ys :=
  (length_append xs ys).trans (Nat.add_comm _ _)
-- END: ch09-old-2-solution

-- BEGIN: ch09-old-3-solution
def map {α β : Type} (f : α → β) : L α → L β
  | .nil => .nil
  | .cons x xs => .cons (f x) (map f xs)

theorem length_map {α β : Type} (f : α → β) : ∀ xs : L α,
    length (map f xs) = length xs
  | .nil => rfl
  | .cons _ xs => congrArg (fun n => n + 1) (length_map f xs)
-- END: ch09-old-3-solution

-- BEGIN: ch09-old-4-solution
-- Homework 4, câu 4.2–4.6. Câu 4.1 là zero_add ở trên.
theorem add_assoc (k m : N) : ∀ n : N, add (add k m) n = add k (add m n)
  | .zero => rfl
  | .succ n => congrArg N.succ (add_assoc k m n)

theorem succ_add (m : N) : ∀ n : N, add (.succ m) n = .succ (add m n)
  | .zero => rfl
  | .succ n => congrArg N.succ (succ_add m n)

theorem add_comm (m : N) : ∀ n : N, add m n = add n m
  | .zero => (zero_add m).symm
  | .succ n => (congrArg N.succ (add_comm m n)).trans (succ_add n m).symm

def mul (m : N) : N → N
  | .zero => .zero
  | .succ n => add (mul m n) m

theorem mul_one (m : N) : mul m (.succ .zero) = m := zero_add m

theorem zero_mul : ∀ n : N, mul .zero n = .zero
  | .zero => rfl
  | .succ n => zero_mul n
-- END: ch09-old-4-solution

-- BEGIN: ch09-old-4-lists
-- Homework 4, câu 4.7–4.10.
theorem append_nil {α : Type} : ∀ xs : L α, append xs .nil = xs
  | .nil => rfl
  | .cons x xs => congrArg (L.cons x) (append_nil xs)

theorem append_assoc {α : Type} (xs ys zs : L α) :
    append (append xs ys) zs = append xs (append ys zs) :=
  match xs with
  | .nil => rfl
  | .cons x tail => congrArg (L.cons x) (append_assoc tail ys zs)

theorem length_append_direct {α : Type} (xs ys : L α) :
    length (append xs ys) = length xs + length ys :=
  match xs with
  | .nil => (Nat.zero_add (length ys)).symm
  | .cons _ tail =>
    (congrArg Nat.succ (length_append_direct tail ys)).trans (Nat.succ_add _ _).symm
-- END: ch09-old-4-lists

-- BEGIN: ch09-old-5-solution
-- Homework 4, câu 8.1–8.2.
example (n : Nat) : 0 + n = n := Nat.zero_add n
example (n : Nat) : n * 1 = n := Nat.mul_one n
example (n : Nat) : 1 * n = n := Nat.one_mul n
example (n : Nat) : (n + 1) + 1 = n + 2 := rfl
example (n : Nat) : 2 * n = n + n :=
  calc
    2 * n = 1 * n + 1 * n := Nat.add_mul 1 1 n
    _ = n + 1 * n := congrArg (fun t => t + 1 * n) (Nat.one_mul n)
    _ = n + n := congrArg (Nat.add n) (Nat.one_mul n)
example (n : Nat) : n ^ 1 = n := Nat.one_mul n
example (n : Nat) : (n + 1) - 1 = n := rfl
example (f : Nat → Nat) : (fun x => f x) = f := rfl
example (p : Nat × Nat) : (p.1, p.2) = p := rfl
example (xs : List Nat) : [] ++ xs = xs := rfl
example (xs : List Nat) : xs ++ [] = xs := List.append_nil xs

-- Với 0+n, 1*n, 2*n, đối số biến chặn bước xét trường hợp.
-- Với n*1 và n^1, một bước rút gọn để lại phép tính 0+n
-- và 1*n tương ứng. Với xs++[], Lean cần phân tích xs.
-- END: ch09-old-5-solution

-- BEGIN: ch09-old-5-reduce
#reduce (fun n : Nat => 0 + n)
#reduce (fun n : Nat => 1 * n)
#reduce (fun n : Nat => n)
#reduce (fun xs : List Nat => xs ++ [])
#reduce (fun xs : List Nat => xs)
-- END: ch09-old-5-reduce

-- BEGIN: ch09-old-5-eta-recursion
-- Homework 4, câu 8.3–8.4. Với Bool phải xét hai hàm dựng.
example (f : Nat → Nat → Nat) : (fun x y => f x y) = f := rfl
example (p : Nat × Nat) : (match p with | (x, y) => (x, y)) = p := rfl

/-- error: Type mismatch -/
#guard_msgs (error, substring := true) in
example (b : Bool) : (match b with | true => true | false => false) = b := rfl

example : ∀ b : Bool, (match b with | true => true | false => false) = b
  | true => rfl
  | false => rfl

def triple : Nat → Nat
  | 0 => 0
  | n + 1 => triple n + 3

example (n : Nat) : triple (n + 1) = triple n + 3 := rfl

/-- error: Type mismatch -/
#guard_msgs (error, substring := true) in
example (n : Nat) : triple n = n * 3 := rfl

theorem triple_eq : ∀ n : Nat, triple n = n * 3
  | 0 => rfl
  | n + 1 => (congrArg (fun t => t + 3) (triple_eq n)).trans (Nat.succ_mul n 3).symm
-- END: ch09-old-5-eta-recursion

-- BEGIN: ch09-old-5-triple-reduce
#reduce (fun n : Nat => triple n)
#reduce (fun n : Nat => n * 3)
-- END: ch09-old-5-triple-reduce

end Solutions.Ch09
