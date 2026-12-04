import OMAStatements.S_mo_234490

theorem OMA.solution : type_of% @OMA.S_mo_234490.main := by
  intro H A θ v I hv hH h1 h2
  have hd : HasDerivAt (fun x : ℝ => A * x ^ θ * H x) _ v :=
    ((Real.hasDerivAt_rpow_const (Or.inl hv.ne')).const_mul A).mul hH.hasDerivAt
  rw [hd.deriv] at h2
  have hp : v * v ^ (θ - 1) = v ^ θ := by
    conv_rhs => rw [show θ = 1 + (θ - 1) by ring]
    rw [Real.rpow_add hv, Real.rpow_one]
  linear_combination (-v * deriv H v - θ * H v) * h1 + v * H v * h2 - A * θ * H v ^ 2 * hp
