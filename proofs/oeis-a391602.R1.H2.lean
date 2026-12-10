import OMAReductions.R_oeis_a391602_R1

/-!
# Step `oeis-a391602.R1.H2`: the certification of `delta 80061344 = 1`

Given the prime factorization of `80061344 * 80061345` as the ten-element set
`{2, 3, 5, 7, 11, 13, 19, 23, 29, 31}`, the quantity
`delta m = pi(gpf(m(m+1))) - omega(m(m+1))` becomes `pi 31 - 10 = 11 - 10 = 1`,
a finite computation.
-/

theorem OMA.solution : OMA.R_oeis_a391602_R1.H2 := by
  intro h1
  unfold OMA.S_oeis_a391602.delta
  rw [h1]
  decide