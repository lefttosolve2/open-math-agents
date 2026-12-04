import OMAStatements.S_mo_234490

theorem OMA.solution : type_of% @OMA.S_mo_234490.main := by
  intro H A θ v I hv hH hvalue hslope
  have hpower : HasDerivAt (fun x : ℝ => x ^ θ) (θ * v ^ (θ - 1)) v :=
    Real.hasDerivAt_rpow_const (Or.inl hv.ne')
  have hproduct : HasDerivAt (fun x : ℝ => A * x ^ θ * H x)
      (A * (θ * v ^ (θ - 1)) * H v + A * v ^ θ * deriv H v) v :=
    (hpower.const_mul A).fun_mul hH.hasDerivAt
  have hsum := hproduct.deriv.symm.trans hslope
  have hshift : v * v ^ (θ - 1) = v ^ θ := by
    calc
      _ = v ^ (1 + (θ - 1)) := by rw [Real.rpow_add hv, Real.rpow_one]
      _ = _ := by rw [show 1 + (θ - 1) = θ by ring]
  have hscaled : θ * (v - I) * H v + v * (v - I) * deriv H v = v * H v := by
    calc
      _ = θ * (A * v ^ θ * H v) * H v + v * (A * v ^ θ * H v) * deriv H v := by
        rw [hvalue]
      _ = v * H v * (A * (θ * v ^ (θ - 1)) * H v + A * v ^ θ * deriv H v) := by
        rw [← hshift]
        ring
      _ = _ := by rw [hsum, mul_one]
  linear_combination hscaled
