import OMAStatements.S_mo_283646

theorem OMA.solution : type_of% @OMA.S_mo_283646.main := by
  intro t x
  have hTime : deriv (fun s : ℝ => x ^ 2 - s) t = -1 :=
    deriv_const_sub_id (x ^ 2)
  have hSpace : deriv (fun y : ℝ => y ^ 2 - t) = fun y => 2 * y := by
    funext y
    rw [deriv_sub_const (f := fun z : ℝ => z ^ 2) t, deriv_pow_field]
    norm_num
  have hSpaceSpace : deriv (deriv (fun y : ℝ => y ^ 2 - t)) x = 2 := by
    rw [hSpace]
    exact (hasDerivAt_const_mul (x := x) (2 : ℝ)).deriv
  rw [hTime, hSpaceSpace]
  norm_num
