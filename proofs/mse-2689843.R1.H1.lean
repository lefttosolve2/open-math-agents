import OMAReductions.R_mse_2689843_R1
import Mathlib

/-!
# Proof of `mse-2689843.R1.H1`

The merged reduction file already proves this hypothesis by a parity invariant
(`denominators_nonzero`); this file records it as the step proof.
-/

theorem OMA.solution : OMA.R_mse_2689843_R1.H1 := OMA.R_mse_2689843_R1.denominators_nonzero
