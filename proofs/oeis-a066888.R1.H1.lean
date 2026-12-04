import OMAReductions.R_oeis_a066888_R1

-- Step oeis-a066888.R1.H1: hypothesis H1 of reduction oeis-a066888.R1
-- Kernel check of every interval (T n, T (n+1)] for n up to 40.

open OMA.S_oeis_a066888 in
theorem OMA.solution : OMA.R_oeis_a066888_R1.H1 := by
  show ∀ n : ℕ, n ≤ 40 → (0 < n → 0 < a n)
  intro n h1 h2
  revert n
  unfold a T
  decide +kernel
