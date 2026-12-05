import LeanBook.Ch24

def main : IO Unit := do
  let fuel := 1000
  let bound := 10000
  IO.println s!"fuel = {fuel}, N = {bound}"
  let naive ← timeit "checkNaive" (IO.lazyPure fun _ => LeanBook.Ch23.checkNaive fuel bound)
  let fast ← timeit "checkFast" (IO.lazyPure fun _ => LeanBook.Ch24.checkFast fuel bound)
  IO.println s!"checkNaive = {naive}; checkFast = {fast}"
