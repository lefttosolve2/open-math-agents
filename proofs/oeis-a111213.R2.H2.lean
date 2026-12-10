import OMAReductions.R_oeis_a111213_R2
import Mathlib

/-!
# oeis-a111213.R2.H2

The merged reduction file reductions/oeis-a111213.R2.lean itself proves this hypothesis, as `side_length_supply : H2`.
-/

theorem OMA.solution : OMA.R_oeis_a111213_R2.H2 :=
  OMA.R_oeis_a111213_R2.side_length_supply
