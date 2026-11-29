import OMAReductions.R_oeis_a065558_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a065558_R1.H4 := by
  unfold OMA.R_oeis_a065558_R1.H4
  intro m n h
  unfold OMA.S_oeis_a065558.psi
  rw [h.primeFactors_mul, Finset.prod_union h.disjoint_primeFactors]
  push_cast
  ring
