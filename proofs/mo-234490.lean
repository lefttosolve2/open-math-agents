import OMAStatements.S_mo_234490

theorem OMA.solution : type_of% @OMA.S_mo_234490.main := by
  intro H A θ v I hv hH hval hder
  have hpow : v ^ (θ - 1) * v = v ^ θ := by
    rw [Real.rpow_sub hv, Real.rpow_one]
    field_simp
  have hp : v ^ θ ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hv θ)
  have hd : deriv (fun x : ℝ => A * x ^ θ * H x) v =
      (A * (θ * v ^ (θ - 1))) * H v + A * v ^ θ * deriv H v := by
    rw [deriv_fun_mul (by apply DifferentiableAt.const_mul; exact (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hv))).differentiableAt) hH]
    simp [Real.deriv_rpow_const]
  rw [hd] at hder
  have hh : (A * (θ * v ^ (θ - 1)) * H v) * v = θ * (v - I) := by
    calc
      _ = θ * (A * v ^ θ * H v) := by rw [← hpow]; ring
      _ = _ := by rw [hval]
  have h2 : (A * (θ * v ^ (θ - 1)) * H v + A * v ^ θ * deriv H v) * v = v := by rw [hder]; ring
  have h3 : (A * v ^ θ * deriv H v) * v = v - θ * (v - I) := by linarith
  have h4 := congrArg (fun z : ℝ => z * H v) h3
  calc
    v * (v - I) * deriv H v = (A * v ^ θ * deriv H v) * v * H v := by rw [← hval]; ring
    _ = (v - θ * (v - I)) * H v := h4
    _ = ((1 - θ) * v + θ * I) * H v := by ring