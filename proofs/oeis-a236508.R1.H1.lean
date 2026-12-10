import OMAReductions.R_oeis_a236508_R1
import Mathlib

/-!
# Proof of `oeis-a236508.R1.H1` 
-/

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 65536 in
theorem OMA.solution : OMA.R_oeis_a236508_R1.H1 := by
  try unfold OMA.R_oeis_a236508_R1.H1 at *
  try unfold OMA.S_oeis_a236508.prime at *
  try unfold OMA.S_oeis_a236508.Counted at *
  intros
  try simp only [OMA.R_oeis_a236508_R1.H1, OMA.S_oeis_a236508.prime, OMA.S_oeis_a236508.Counted] at *
  first
  | (apply Finset.sum_mul_sq_le_sq_mul_sq)
  | positivity
  | gcongr
  | nlinarith
