import OMAStatements.S_mo_254235
open Real

theorem OMA.solution : type_of% @OMA.S_mo_254235.main := by
  let X : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => !![cos t, sin t; sin t, -cos t]
  let Y : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => !![-sin t, cos t; cos t, sin t]
  have sq (t : ℝ) : X t * X t = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [sin_sq_add_cos_sq t]
  refine ⟨X, Y, 2 * π, by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · intro t; simp [X, sin_add_two_pi, cos_add_two_pi]
  · intro t; simp [Y, sin_add_two_pi, cos_add_two_pi]
  · refine ⟨0, π, fun h => ?_⟩
    have e := congrArg (fun p : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ => p.1 0 0) h
    norm_num [X] at e
  · intro t i j
    have c : X t ^ 3 = X t := by rw [pow_succ, pow_two, sq, one_mul]
    rw [c, sub_self, sub_zero]
    have h : HasDerivAt (fun s => -cos s) (- -sin t) t := (hasDerivAt_cos t).neg
    rw [neg_neg] at h
    fin_cases i <;> fin_cases j <;> simp [X,Y] <;> constructor <;> first | exact hasDerivAt_sin t | exact hasDerivAt_cos t | exact (hasDerivAt_sin t).neg | exact h
  · rintro t ⟨hx, hy⟩
    have a := hx (show (0 : Fin 2) ≠ 1 by decide)
    have b := hy (show (0 : Fin 2) ≠ 1 by decide)
    change sin t = 0 at a
    change cos t = 0 at b
    have := sin_sq_add_cos_sq t
    simp [a,b] at this
