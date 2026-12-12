import OMAReductions.R_oeis_a279144_R1_H2_R3_H3_R1_H1_R1

-- Step oeis-a279144.R1.H2.R3.H3.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a279144.R1.H2.R3.H3.R1.H1.R1
-- Credit: @ksepehr

-- The finite grid of @qu1r0ra is already imported by this step.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/oeis-a279144.R1.lean#L144-L177 (via LTS Wiki)
open private cell_eq_gridVal from OMAReductions.R_oeis_a279144_R1

theorem OMA.solution : OMA.R_oeis_a279144_R1_H2_R3_H3_R1_H1_R1.H1  := by
  intro t hl hu hm
  have et : t = 14 := by omega
  subst t
  rw [cell_eq_gridVal 14 (by decide)]
  decide +kernel
