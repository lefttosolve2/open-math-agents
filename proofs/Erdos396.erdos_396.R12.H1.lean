import OMAReductions.R_Erdos396_erdos_396_R12
import Mathlib

/-!
# `Erdos396.erdos_396.R12.H1`

The pinned reduction module for this step already discharges its own `H1` hypothesis: the public
theorem `verified_fixed_prime_scarcity` in `OMA.R_Erdos396_erdos_396_R12` has type `H1`, so the
step follows from it verbatim.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R12.H1 :=
  OMA.R_Erdos396_erdos_396_R12.verified_fixed_prime_scarcity
