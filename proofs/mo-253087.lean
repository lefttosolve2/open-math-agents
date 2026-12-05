import OMAStatements.S_mo_253087

theorem OMA.solution : type_of% @OMA.S_mo_253087.main := by
  intro θ t
  have secondDerivSinMul (c : ℝ) :
      deriv (deriv (fun s => Real.sin s * c)) t = -(Real.sin t * c) := by
    have firstDeriv : deriv (fun s => Real.sin s * c) = fun u => Real.cos u * c := by
      funext u
      exact ((Real.hasDerivAt_sin u).mul_const c).deriv
    rw [firstDeriv]
    simpa only [neg_mul] using ((Real.hasDerivAt_cos t).mul_const c).deriv
  refine ⟨?_, ?_, ?_, secondDerivSinMul (Real.cos θ), secondDerivSinMul (Real.sin θ), ?_⟩
  · calc
      (Real.sin t * Real.cos θ) ^ 2 + (Real.sin t * Real.sin θ) ^ 2 + Real.cos t ^ 2 =
          Real.sin t ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) + Real.cos t ^ 2 := by ring
      _ = 1 := by simp only [Real.sin_sq_add_cos_sq, mul_one]
  · simp [Real.sin_zero, Real.cos_zero]
  · simp [Real.sin_pi, Real.cos_pi]
  · change deriv (deriv Real.cos) t = -Real.cos t
    rw [Real.deriv_cos']
    exact (Real.hasDerivAt_sin t).neg.deriv
