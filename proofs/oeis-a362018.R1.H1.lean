import OMAReductions.R_oeis_a362018_R1
import Mathlib

/-!
The decimal digits of 327 ^ 2 = 106929 and of 2 ^ 327 are computed, and the sublist relation
between the two explicit digit lists is decided.
-/

theorem OMA.solution : OMA.R_oeis_a362018_R1.H1 := by
  unfold OMA.R_oeis_a362018_R1.H1 OMA.S_oeis_a362018.IsTerm
  rw [show (2 : ℕ) ^ 327 = (2 ^ 109) ^ 3 from by rw [← pow_mul]]
  norm_num
  decide
