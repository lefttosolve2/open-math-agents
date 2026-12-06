import OMAStatements.S_mo_253087

theorem OMA.solution : type_of% @OMA.S_mo_253087.main := by
  intro θ t
  have hSin (c : ℝ) :
      deriv (fun u => deriv (fun s => Real.sin s * c) u) t = -(Real.sin t * c) := by
    have he : (fun u => deriv (fun s => Real.sin s * c) u) =
        (fun u => Real.cos u * c) := funext (fun u => ((Real.hasDerivAt_sin u).mul_const c).deriv)
    rw [he, ((Real.hasDerivAt_cos t).mul_const c).deriv, neg_mul]
  refine ⟨?_, by simp, by simp, hSin _, hSin _, ?_⟩
  · calc
      (Real.sin t*Real.cos θ)^2 + (Real.sin t*Real.sin θ)^2 + (Real.cos t)^2 =
          (Real.sin t)^2 * ((Real.sin θ)^2 + (Real.cos θ)^2) + (Real.cos t)^2 := by ring
      _ = 1 := by rw [Real.sin_sq_add_cos_sq θ, mul_one, Real.sin_sq_add_cos_sq t]
  · rw [show (fun u => deriv Real.cos u) = (fun u => -Real.sin u) from
        funext (fun u => (Real.hasDerivAt_cos u).deriv)]
    exact (Real.hasDerivAt_sin t).neg.deriv
