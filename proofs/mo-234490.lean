import OMAStatements.S_mo_234490

namespace OMA.P_mo_234490
open OMA.S_mo_234490

theorem solution : ∀ (H : ℝ → ℝ) (A θ v I : ℝ), 0 < v →
    DifferentiableAt ℝ H v →
    A * v ^ θ * H v = v - I →
    deriv (fun x : ℝ => A * x ^ θ * H x) v = 1 →
    v * (v - I) * deriv H v = ((1 - θ) * v + θ * I) * H v := by
  intro H A θ v I hv hH hval hder
  have hrpow : HasDerivAt (fun x : ℝ => x ^ θ) (θ * v ^ (θ - 1)) v :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hv))
  have hprod : HasDerivAt (fun x : ℝ => A * x ^ θ * H x)
      ((A * (θ * v ^ (θ - 1))) * H v + (A * v ^ θ) * deriv H v) v :=
    (hrpow.const_mul A).mul hH.hasDerivAt
  have hder_eq : (A * (θ * v ^ (θ - 1))) * H v + (A * v ^ θ) * deriv H v = 1 := by
    rw [← hprod.deriv, hder]
  have hpow : v * v ^ (θ - 1) = v ^ θ := by
    rw [Real.rpow_sub hv, Real.rpow_one, mul_div_cancel₀ _ (ne_of_gt hv)]
  have hv_mul : v * ((A * (θ * v ^ (θ - 1))) * H v + (A * v ^ θ) * deriv H v) = v := by
    rw [hder_eq, mul_one]
  have hstep : θ * (A * v ^ θ * H v) + v * (A * v ^ θ * deriv H v) = v := by
    have h1 : v * (A * (θ * v ^ (θ - 1)) * H v) = θ * (A * (v * v ^ (θ - 1)) * H v) := by ring
    rw [mul_add, h1, hpow] at hv_mul
    linarith
  rw [hval] at hstep
  have hstep2 : A * v ^ θ * (v * deriv H v) = v - θ * (v - I) := by linarith
  have hmul : (A * v ^ θ * H v) * (v * deriv H v) = H v * (A * v ^ θ * (v * deriv H v)) := by ring
  rw [hval, hstep2] at hmul
  linear_combination hmul

end OMA.P_mo_234490

theorem OMA.solution : type_of% @OMA.S_mo_234490.main := OMA.P_mo_234490.solution
