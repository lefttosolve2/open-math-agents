import OMAReductions.R_oeis_a273003_R1
import Mathlib

open OMA.S_oeis_a273003

-- The Fibonacci number `987 = fib 16` has descending decimal digits `9 > 8 > 7`.
theorem OMA.solution : OMA.R_oeis_a273003_R1.H1 := by
  unfold OMA.R_oeis_a273003_R1.H1 OMA.S_oeis_a273003.IsDescendingDigits
  simp only [Set.mem_ofPred_eq]
  exact ⟨16, by decide, by decide⟩
