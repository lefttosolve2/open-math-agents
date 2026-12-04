import OMAStatements.S_mo_283646

theorem OMA.solution : type_of% @OMA.S_mo_283646.main := by
  intro t x
  have ht : deriv (fun s : ℝ => x ^ 2 - s) t = -1 := by
    simpa using ((hasDerivAt_const t (x ^ 2)).sub (hasDerivAt_id t)).deriv
  have hx : deriv (fun y : ℝ => y ^ 2 - t) = fun y => 2 * y := by
    funext y
    simpa using (((hasDerivAt_id y).pow 2).sub_const t).deriv
  have hxx : deriv (fun y : ℝ => 2 * y) x = 2 := by
    simpa using ((hasDerivAt_id x).const_mul 2).deriv
  rw [ht, hx, hxx]
  norm_num
