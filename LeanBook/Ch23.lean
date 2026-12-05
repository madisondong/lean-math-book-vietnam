namespace LeanBook.Ch23

-- BEGIN: ch23-spec
inductive Collatz : Nat → Prop where
  | one : Collatz 1
  | double (n : Nat) : Collatz n → Collatz (2 * n)
  | odd (n : Nat) : n % 2 = 1 → Collatz (3 * n + 1) → Collatz n

def CollatzUpTo (N : Nat) : Prop :=
  ∀ n, 0 < n → n ≤ N → Collatz n
-- END: ch23-spec

-- BEGIN: ch23-step
def step (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

theorem step_sound {n : Nat} (h : Collatz (step n)) : Collatz n := by
  unfold step at h
  split at h
  · rename_i he
    have hn : n = 2 * (n / 2) := by omega
    exact hn.symm ▸ Collatz.double (n / 2) h
  · exact Collatz.odd n (by omega) h

theorem step_pos {n : Nat} (hn : 0 < n) : 0 < step n := by
  unfold step
  split <;> omega
-- END: ch23-step

-- BEGIN: ch23-single
def reaches : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, n => if n = 1 then true else reaches fuel (step n)

theorem reaches_sound (fuel : Nat) (n : Nat)
    (h : reaches fuel n = true) : Collatz n := by
  induction fuel generalizing n with
  | zero => simp [reaches] at h
  | succ fuel ih =>
      by_cases hn : n = 1
      · exact hn.symm ▸ Collatz.one
      · exact step_sound (ih (step n) (by simpa [reaches, hn] using h))
-- END: ch23-single

-- BEGIN: ch23-batch
def checkNaive (fuel : Nat) : Nat → Bool
  | 0 => true
  | N + 1 => reaches fuel (N + 1) && checkNaive fuel N

theorem checkNaive_sound (fuel N : Nat) (h : checkNaive fuel N = true) :
    CollatzUpTo N := by
  induction N with
  | zero => intro n hn hle; omega
  | succ N ih =>
      have both : reaches fuel (N + 1) = true ∧ checkNaive fuel N = true := by
        simpa only [checkNaive, Bool.and_eq_true] using h
      intro n hn hle
      by_cases he : n = N + 1
      · exact he.symm ▸ reaches_sound fuel (N + 1) both.1
      · exact ih both.2 n hn (by omega)
-- END: ch23-batch

-- BEGIN: ch23-run
#eval reaches 100 27
#eval reaches 112 27

theorem naive_upto_10 : CollatzUpTo 10 :=
  checkNaive_sound 30 10 (by decide)

theorem naive_upto_12_kernel : CollatzUpTo 12 :=
  checkNaive_sound 30 12 (by decide +kernel)

#print axioms naive_upto_12_kernel
-- END: ch23-run

end LeanBook.Ch23
