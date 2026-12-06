import OMAStatements.S_mo_181963

-- Problem: MO 181963 (Zeckendorf: the Fibonacci numbers indexed by zeckendorf n sum to n)
-- Credit: @dashu-code

theorem OMA.solution : type_of% @OMA.S_mo_181963.main := by
  intro n
  exact Nat.sum_zeckendorf_fib n
