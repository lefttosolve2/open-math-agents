import OMAStatements.S_mo_283646

theorem OMA.solution : type_of% @OMA.S_mo_283646.main := by
  intro t x
  have h1 : deriv (fun s : ℝ => x ^ 2 - s) t = -1 := by
    simpa using ((hasDerivAt_id' t).const_sub (x ^ 2)).deriv
  have h2 : deriv (fun y : ℝ => y ^ 2 - t) = fun y => 2 * y := by
    funext y
    rw [((hasDerivAt_pow 2 y).sub_const t).deriv]
    norm_num
  have h3 : deriv (fun y : ℝ => 2 * y) x = 2 := by
    simpa using ((hasDerivAt_id' x).const_mul (2:ℝ)).deriv
  rw [h1, h2, h3]
  norm_num
