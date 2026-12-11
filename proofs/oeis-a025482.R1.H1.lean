import OMAReductions.R_oeis_a025482_R1

-- Step oeis-a025482.R1.H1: hypothesis H1 of reduction oeis-a025482.R1
-- Credit: @theopavlove
-- H1 := a 257 = 17
-- The definition of `a` is well-founded recursion, so `decide` cannot reduce it; the two
-- equation lemmas unfold `a` one step at a time, and `simp` evaluates `a 257` down to `17`
-- (each recursive call is on `(n+1)/3 < n+1`, so the unfolding terminates).

theorem OMA.solution : OMA.R_oeis_a025482_R1.H1 := by
  show OMA.S_oeis_a025482.a 257 = 17
  simp [OMA.S_oeis_a025482.a.eq_1, OMA.S_oeis_a025482.a.eq_2]
