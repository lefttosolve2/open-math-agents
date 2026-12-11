import OMAReductions.R_mo_368401_R2

/-!
# mo-368401, step R2.H1: the 2×2 rational orthogonal Cauchy-like matrix

Credit: @bigdegenenergy

Explicit witness: `x = (0, -5)`, `y = (-1, 4)`, `r = (4/5, 12/5)`, `s = (1, 3)`, which gives
`C = [[4/5, -3/5], [-3/5, -4/5]]`, an orthogonal matrix.
-/

theorem OMA.solution : OMA.R_mo_368401_R2.H1 := by
  unfold OMA.R_mo_368401_R2.H1
  refine ⟨![0, -5], ![-1, 4], ![4/5, 12/5], ![1, 3], ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_368401.cauchyLike, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
