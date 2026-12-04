import OMAReductions.R_oeis_a319476_R1

-- Step oeis-a319476.R1.H1: hypothesis H1 of reduction oeis-a319476.R1
-- Both cases n = 1 and n = 2 are decided by kernel computation (24 permutations for n = 2).

open OMA.S_oeis_a319476 in
theorem OMA.solution : OMA.R_oeis_a319476_R1.H1 := by
  show ∀ n : ℕ, 1 ≤ n → n ≤ 2 → a (n ^ 2) = b (n - 1) - 1
  intro n h1 h2
  interval_cases n
  · decide +kernel
  · decide +kernel
