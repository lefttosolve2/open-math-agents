import OMAReductions.R_oeis_a087952_R1_H2_R1

/-!
# Proof of `oeis-a087952.R1.H2.R1.H1`

Proves `OMA.R_oeis_a087952_R1_H2_R1.H1` (for `250 < n ≤ 320`, there exists a prime `p ≡ 1 (mod n)`
with `n ^ 2 < p < 2 * n ^ 2`). The parent reduction file already carries the explicit verified
witness table and exposes it as `OMA.R_oeis_a087952_R1_H2_R1.H1_holds`; credit for the witness table
belongs to the author of the parent reduction.
-/

theorem OMA.solution : OMA.R_oeis_a087952_R1_H2_R1.H1 :=
  OMA.R_oeis_a087952_R1_H2_R1.H1_holds
