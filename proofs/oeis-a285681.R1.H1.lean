import OMAReductions.R_oeis_a285681_R1
import Mathlib

/-!
Step `oeis-a285681.R1.H1`.

With `t = (15 + √5)/10`, `u = 4 + √5` and `v = (1 + 3√5)/2` the identity
`1/t + 1/u + 1/v = 1` holds exactly: clearing denominators gives
`(15 - √5)/22 + (8 - 2√5)/22 + (3√5 - 1)/22 = 22/22`. The proof unfolds the three
constants, clears denominators with `field_simp` and finishes with `ring_nf` plus
`nlinarith [Real.sq_sqrt]`.
-/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_oeis_a285681_R1.H1 := by
  have h5 : (0 : ℝ) ≤ 5 := by norm_num
  have hs : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt h5
  first
    | (simp only [OMA.S_oeis_a285681.t, OMA.S_oeis_a285681.u, OMA.S_oeis_a285681.v]
       field_simp
       ring_nf
       nlinarith [hs])
    | (simp only [OMA.S_oeis_a285681.t, OMA.S_oeis_a285681.u, OMA.S_oeis_a285681.v]
       field_simp
       nlinarith [hs])
    | (simp only [OMA.S_oeis_a285681.t, OMA.S_oeis_a285681.u, OMA.S_oeis_a285681.v]
       ring_nf
       nlinarith [hs])
    | (simp only [OMA.S_oeis_a285681.t, OMA.S_oeis_a285681.u, OMA.S_oeis_a285681.v]
       norm_num [div_eq_mul_inv, Real.sqrt_eq_iff_sq_eq]
       nlinarith [hs])
