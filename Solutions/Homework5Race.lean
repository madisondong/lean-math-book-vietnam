/-! Homework 5, Investigation C. Đường đi ngắn nhất trong trò chơi về 1. -/

namespace RaceToOne

-- BEGIN: hw5-c-path
inductive Path : Nat → Nat → Type where
  | done : Path 1 0
  | minus_one {n k : Nat} : Path (n + 1) k → Path (n + 2) (k + 1)
  | div_two {n k : Nat} : 0 < n → Path n k → Path (2 * n) (k + 1)
  | div_three {n k : Nat} : 0 < n → Path n k → Path (3 * n) (k + 1)

structure Shortest (n : Nat) where
  length : Nat
  path : Path n length
  optimal : ∀ k : Nat, Path n k → length ≤ k
-- END: hw5-c-path

-- BEGIN: hw5-c-countdown
def playTenSlow : Path 10 4 :=
  .div_two (n := 5) (by decide)
    (.minus_one (.div_two (n := 2) (by decide) (.div_two (n := 1) (by decide) .done)))

def playTen : Path 10 3 :=
  .minus_one (.div_three (n := 3) (by decide) (.div_three (n := 1) (by decide) .done))

def countdown : (n : Nat) → Path (n + 1) n
  | 0 => .done
  | n + 1 => .minus_one (countdown n)
-- END: hw5-c-countdown

-- BEGIN: hw5-c-first-small
theorem zero_start {n : Nat} : Path n 0 → n = 1
  | .done => rfl

theorem one_step_start {n : Nat} (p : Path n 1) : n = 2 ∨ n = 3 := by
  cases p with
  | minus_one q => have := zero_start q; omega
  | div_two _ q => have := zero_start q; omega
  | div_three _ q => have := zero_start q; omega
-- END: hw5-c-first-small

-- BEGIN: hw5-c-small
def shortestTwo : Shortest 2 where
  length := 1
  path := .div_two (n := 1) (by decide) .done
  optimal k p := by
    cases k with
    | zero => have := zero_start p; omega
    | succ k => omega

def playFour : Path 4 2 := .div_two (n := 2) (by decide) shortestTwo.path

theorem four_minimum (k : Nat) (p : Path 4 k) : 2 ≤ k := by
  match k with
  | 0 => have := zero_start p; omega
  | 1 => have := one_step_start p; omega
  | k + 2 => omega
-- END: hw5-c-small

-- BEGIN: hw5-c-ten
theorem two_step_start {n : Nat} (p : Path n 2) : n = 3 ∨ n = 4 ∨ n = 6 ∨ n = 9 := by
  cases p with
  | minus_one q => have := one_step_start q; omega
  | div_two _ q => have := one_step_start q; omega
  | div_three _ q => have := one_step_start q; omega

def shortestTen : Shortest 10 where
  length := 3
  path := playTen
  optimal k p := by
    match k with
    | 0 => have := zero_start p; omega
    | 1 => have := one_step_start p; omega
    | 2 => have := two_step_start p; omega
    | k + 3 => omega
-- END: hw5-c-ten

-- BEGIN: hw5-c-first
theorem firstMoves {n k : Nat} (p : Path n (k + 1)) :
    Nonempty (Path (n - 1) k) ∨
      (n % 2 = 0 ∧ Nonempty (Path (n / 2) k)) ∨
      (n % 3 = 0 ∧ Nonempty (Path (n / 3) k)) := by
  cases p with
  | minus_one q => exact Or.inl ⟨q⟩
  | @div_two m _ _ q =>
    have he : m = 2 * m / 2 := by omega
    exact Or.inr (Or.inl ⟨by omega, ⟨he ▸ q⟩⟩)
  | @div_three m _ _ q =>
    have he : m = 3 * m / 3 := by omega
    exact Or.inr (Or.inr ⟨by omega, ⟨he ▸ q⟩⟩)
-- END: hw5-c-first

-- BEGIN: hw5-c-eleven
def playElevenGreedy : Path 11 5 := .minus_one playTenSlow

def playEleven : Path 11 4 := .minus_one playTen

def shortestEleven : Shortest 11 where
  length := 4
  path := playEleven
  optimal k p := by
    cases k with
    | zero => have := zero_start p; omega
    | succ k =>
      rcases firstMoves p with ⟨q⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · obtain ⟨tail⟩ := q
        exact Nat.succ_le_succ (shortestTen.optimal k tail)
      · omega
      · omega
-- END: hw5-c-eleven

structure Candidate (n : Nat) where
  length : Nat
  path : Path n length

def Path.reindex {m n k : Nat} (h : m = n) (p : Path m k) : Path n k :=
  h ▸ p

def afterMinus {n : Nat} (hn : 1 < n) (q : Shortest (n - 1)) : Candidate n :=
  have he₁ : (n - 2) + 1 = n - 1 := by omega
  have he₂ : (n - 2) + 2 = n := by omega
  ⟨q.length + 1, Path.reindex he₂ (Path.minus_one (q.path.reindex he₁.symm))⟩

def afterTwo {n : Nat} (hn : 1 < n) (hd : n % 2 = 0)
    (q : Shortest (n / 2)) : Candidate n :=
  have he : 2 * (n / 2) = n := by omega
  ⟨q.length + 1, Path.reindex he (Path.div_two (by omega) q.path)⟩

def afterThree {n : Nat} (hn : 1 < n) (hd : n % 3 = 0)
    (q : Shortest (n / 3)) : Candidate n :=
  have he : 3 * (n / 3) = n := by omega
  ⟨q.length + 1, Path.reindex he (Path.div_three (by omega) q.path)⟩

-- BEGIN: hw5-c-minimum
def prefer {n : Nat} (a : Candidate n) : Option (Candidate n) → Candidate n
  | none => a
  | some b => if a.length ≤ b.length then a else b

theorem prefer_le_initial {n : Nat} (a : Candidate n) (b : Option (Candidate n)) :
    (prefer a b).length ≤ a.length := by
  cases b with
  | none => exact Nat.le_refl _
  | some b =>
    by_cases h : a.length ≤ b.length
    · simp [prefer, h]
    · simpa [prefer, h] using Nat.le_of_lt (Nat.lt_of_not_ge h)

theorem prefer_le_other {n : Nat} (a b : Candidate n) :
    (prefer a (some b)).length ≤ b.length := by
  by_cases h : a.length ≤ b.length
  · simp [prefer, h]
  · simp [prefer, h]
-- END: hw5-c-minimum

-- BEGIN: hw5-c-successors
def solveSuccessors (n : Nat) (hn : 1 < n)
    (previous : ∀ m : Nat, m < n → 0 < m → Shortest m) : Shortest n := by
  let sub := previous (n - 1) (by omega) (by omega)
  let a := afterMinus hn sub
  let b : Option (Candidate n) :=
    if h : n % 2 = 0 then some (afterTwo hn h (previous (n / 2) (by omega) (by omega)))
    else none
  let c : Option (Candidate n) :=
    if h : n % 3 = 0 then some (afterThree hn h (previous (n / 3) (by omega) (by omega)))
    else none
  let pick := prefer (prefer a b) c
  refine ⟨pick.length, pick.path, ?_⟩
  intro k p
  cases k with
  | zero => have := zero_start p; omega
  | succ k =>
    rcases firstMoves p with ⟨q⟩ | ⟨h, ⟨q⟩⟩ | ⟨h, ⟨q⟩⟩
    · obtain ⟨tail⟩ := q
      calc
        pick.length ≤ (prefer a b).length := prefer_le_initial _ _
        _ ≤ a.length := prefer_le_initial _ _
        _ ≤ k + 1 := Nat.succ_le_succ (sub.optimal k tail)
    · let next := previous (n / 2) (by omega) (by omega)
      have hb : b = some (afterTwo hn h next) := by simp [b, next, h]
      calc
        pick.length ≤ (prefer a b).length := prefer_le_initial _ _
        _ ≤ (afterTwo hn h next).length := by rw [hb]; exact prefer_le_other _ _
        _ ≤ k + 1 := Nat.succ_le_succ (next.optimal k q)
    · let next := previous (n / 3) (by omega) (by omega)
      have hc : c = some (afterThree hn h next) := by simp [c, next, h]
      calc
        pick.length ≤ (afterThree hn h next).length := by
          show (prefer (prefer a b) c).length ≤ _
          rw [hc]
          exact prefer_le_other _ _
        _ ≤ k + 1 := Nat.succ_le_succ (next.optimal k q)
-- END: hw5-c-successors

-- BEGIN: hw5-c-bellman
def shortestOne : Shortest 1 := ⟨0, .done, fun _ _ => Nat.zero_le _⟩

def shortest (n : Nat) (hn : 0 < n) : Shortest n :=
  if h : n = 1 then h.symm ▸ shortestOne
  else solveSuccessors n (by omega) (fun m hm hmPos => shortest m hmPos)
termination_by n
decreasing_by exact hm

def optimalCost (n : Nat) : Nat :=
  if hn : 0 < n then (shortest n hn).length else 0
-- END: hw5-c-bellman

theorem shortest_length_unique {n : Nat} (a b : Shortest n) : a.length = b.length :=
  Nat.le_antisymm (a.optimal b.length b.path) (b.optimal a.length a.path)

example : (shortest 1 (by decide)).length = 0 :=
  shortest_length_unique (shortest 1 (by decide)) shortestOne
example : (shortest 2 (by decide)).length = 1 :=
  shortest_length_unique (shortest 2 (by decide)) shortestTwo
example : (shortest 10 (by decide)).length = 3 :=
  shortest_length_unique (shortest 10 (by decide)) shortestTen
example : (shortest 11 (by decide)).length = 4 :=
  shortest_length_unique (shortest 11 (by decide)) shortestEleven

def greedyNext (n : Nat) : Nat :=
  if n % 3 = 0 then n / 3 else if n % 2 = 0 then n / 2 else n - 1

def greedyCost (n : Nat) : Nat :=
  if hn : 1 < n then greedyCost (greedyNext n) + 1 else 0
termination_by n
decreasing_by
  unfold greedyNext
  split
  · omega
  · split <;> omega

def optimalRow (prior : Array Nat) (n : Nat) : Nat :=
  let a := prior[n - 1]!
  let b := if n % 2 = 0 then min a prior[n / 2]! else a
  let c := if n % 3 = 0 then min b prior[n / 3]! else b
  c + 1

def greedyRow (prior : Array Nat) (n : Nat) : Nat :=
  prior[greedyNext n]! + 1

def costTable (row : Array Nat → Nat → Nat) (bound : Nat) : Array Nat :=
  (List.range (bound - 1)).foldl (fun xs i => xs.push (row xs (i + 2))) #[0, 0]

def compareCosts (bound : Nat) : Nat × Nat × Nat :=
  let opt := costTable optimalRow bound
  let greedy := costTable greedyRow bound
  (List.range bound).foldl (fun (less, same, more) i =>
    let n := i + 1
    if opt[n]! < greedy[n]! then (less + 1, same, more)
    else if opt[n]! = greedy[n]! then (less, same + 1, more)
    else (less, same, more + 1)) (0, 0, 0)

def tableAgrees (bound : Nat) : Bool :=
  let opt := costTable optimalRow bound
  let greedy := costTable greedyRow bound
  (List.range bound).all (fun i =>
    let n := i + 1
    opt[n]! == optimalCost n && greedy[n]! == greedyCost n)

-- BEGIN: hw5-c-checks
#eval (optimalCost 10, greedyCost 10)
#eval (optimalCost 11, greedyCost 11)
#eval tableAgrees 100
#eval compareCosts 10000
-- END: hw5-c-checks

end RaceToOne
