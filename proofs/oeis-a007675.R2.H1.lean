import OMAReductions.R_oeis_a007675_R2

/-!
The bounded range is already established inside the reduction file by a kernel computation over
the primes below 501; this step re-exports that lemma.
-/

theorem OMA.solution : OMA.R_oeis_a007675_R2.H1 :=
  OMA.R_oeis_a007675_R2.H1_proof
