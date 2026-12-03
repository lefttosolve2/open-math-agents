import OMAStatements.S_mo_234490

theorem OMA.solution : type_of% @OMA.S_mo_234490.main := by
  intro H A θ v I hv hH hval hder
  have hpow : HasDerivAt (fun x : ℝ => x ^ θ) (θ * v ^ (θ - 1)) v :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hv))
  have h1 : HasDerivAt (fun x : ℝ => A * x ^ θ) (A * (θ * v ^ (θ - 1))) v :=
    hpow.const_mul A
  have hprod : HasDerivAt (fun x : ℝ => A * x ^ θ * H x)
      (A * (θ * v ^ (θ - 1)) * H v + A * v ^ θ * deriv H v) v :=
    h1.mul hH.hasDerivAt
  have heq : A * (θ * v ^ (θ - 1)) * H v + A * v ^ θ * deriv H v = 1 := by
    rw [← hprod.deriv]
    exact hder
  have hvpow' : v ^ (θ - 1) * v = v ^ θ := by
    rw [sub_eq_add_neg, Real.rpow_add hv, Real.rpow_neg_one, mul_assoc,
      inv_mul_cancel₀ (ne_of_gt hv), mul_one]
  have hmul : v * (A * (θ * v ^ (θ - 1)) * H v + A * v ^ θ * deriv H v) = v * 1 :=
    congrArg (fun t => v * t) heq
  have hterm1 : v * (A * (θ * v ^ (θ - 1)) * H v) = θ * (v - I) := by
    calc
      v * (A * (θ * v ^ (θ - 1)) * H v)
          = θ * (A * (v ^ (θ - 1) * v) * H v) := by ring
      _ = θ * (A * v ^ θ * H v) := by rw [hvpow']
      _ = θ * (v - I) := by rw [hval]
  have hterm2 : v * (A * v ^ θ * deriv H v) * H v = v * (v - I) * deriv H v := by
    calc
      v * (A * v ^ θ * deriv H v) * H v
          = v * (A * v ^ θ * H v) * deriv H v := by ring
      _ = v * (v - I) * deriv H v := by rw [hval]
  rw [mul_add, hterm1, mul_one] at hmul
  have hmul2 := congrArg (fun t => t * H v) hmul
  rw [add_mul, hterm2] at hmul2
  linarith
