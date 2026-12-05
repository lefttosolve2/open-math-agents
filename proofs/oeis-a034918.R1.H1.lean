import OMAReductions.R_oeis_a034918_R1

-- Step oeis-a034918.R1.H1. Credit: @derek1403

open Matrix

theorem OMA.solution : OMA.R_oeis_a034918_R1.H1 := by
  intro n A i hzero
  have hrows : Function.update (A i) i.rev 1 + Function.update (A i) i.rev (-1) =
      (2 : ℤ) • A i := by
    funext j
    by_cases hj : j = i.rev
    · subst j
      simp [hzero]
    · simp [Function.update_of_ne hj, two_mul]
  rw [← det_updateRow_add, hrows, det_updateRow_smul, updateRow_eq_self]
