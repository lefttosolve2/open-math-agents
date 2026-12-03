import OMAStatements.S_mo_283646

theorem OMA.solution : type_of% @OMA.S_mo_283646.main := by
  intro t x
  have hdt : deriv (fun s : ℝ => x ^ 2 - s) t = -1 := by
    have h : HasDerivAt (fun s : ℝ => x ^ 2 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (x ^ 2)
    exact h.deriv
  have hdx1 : deriv (fun y : ℝ => y ^ 2 - t) = fun y : ℝ => 2 * y := by
    funext y
    have h : HasDerivAt (fun z : ℝ => z ^ 2 - t) (2 * y ^ 1) y :=
      (hasDerivAt_pow 2 y).sub_const t
    rw [h.deriv]; ring
  have hdx2 : deriv (deriv (fun y : ℝ => y ^ 2 - t)) x = 2 := by
    rw [hdx1]
    have h : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    exact h.deriv
  rw [hdt, hdx2]
  constructor <;> norm_num
