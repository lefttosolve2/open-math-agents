import OMAReductions.R_oeis_a089348_R1_H2_R1

-- Step oeis-a089348.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a089348.R1.H2.R1
-- Credit: @AaronChapman (wrap of reduction `H1_holds`; finite certificates from the merged reduction / @adammcarter #221732)

/-!
The reduction file itself proves this hypothesis as `H1_holds`
(finite slab `3000 < n ≤ 3150`).
-/

theorem OMA.solution : OMA.R_oeis_a089348_R1_H2_R1.H1 :=
  OMA.R_oeis_a089348_R1_H2_R1.H1_holds
