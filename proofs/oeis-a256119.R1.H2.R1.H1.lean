import OMAReductions.R_oeis_a256119_R1_H2_R1

/-!
# Proof of `oeis-a256119.R1.H2.R1.H1`

Proves `OMA.R_oeis_a256119_R1_H2_R1.H1` (for `300 < n ≤ 450`, `2 * n = 2 * p + k * (3 * k - 1)`
with `p = 0` or `p` an odd prime). The parent reduction file already carries the explicit verified
witness table and exposes it as `OMA.R_oeis_a256119_R1_H2_R1.H1_holds`; credit for the witness table
belongs to the author of the parent reduction.
-/

theorem OMA.solution : OMA.R_oeis_a256119_R1_H2_R1.H1 :=
  OMA.R_oeis_a256119_R1_H2_R1.H1_holds
