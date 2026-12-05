import OMAStatements.S_mo_253087

namespace OMA.P_mo_253087

theorem solution : type_of% @OMA.S_mo_253087.main := by
  intro θ t
  have h1 : (Real.sin t * Real.cos θ) ^ 2 + (Real.sin t * Real.sin θ) ^ 2 + Real.cos t ^ 2 = 1 := by
    have hs1 := Real.sin_sq_add_cos_sq t
    have hs2 := Real.sin_sq_add_cos_sq θ
    calc (Real.sin t * Real.cos θ) ^ 2 + (Real.sin t * Real.sin θ) ^ 2 + Real.cos t ^ 2
        = Real.sin t ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) + Real.cos t ^ 2 := by ring
      _ = Real.sin t ^ 2 + Real.cos t ^ 2 := by rw [hs2, mul_one]
      _ = 1 := hs1
  have hd_sin : ∀ c : ℝ, (fun u : ℝ => deriv (fun s : ℝ => Real.sin s * c) u) =
      fun u => Real.cos u * c := fun c => funext fun u =>
    ((Real.hasDerivAt_sin u).mul_const c).deriv
  have hd_cos : (fun u : ℝ => deriv Real.cos u) = fun u => -Real.sin u :=
    funext fun u => (Real.hasDerivAt_cos u).deriv
  refine ⟨h1, by simp, by simp [Real.sin_pi, Real.cos_pi], ?_, ?_, ?_⟩
  · rw [hd_sin (Real.cos θ)]
    have h := ((Real.hasDerivAt_cos t).mul_const (Real.cos θ)).deriv
    linarith
  · rw [hd_sin (Real.sin θ)]
    have h := ((Real.hasDerivAt_cos t).mul_const (Real.sin θ)).deriv
    linarith
  · rw [hd_cos]
    exact ((Real.hasDerivAt_sin t).fun_neg).deriv

end OMA.P_mo_253087

theorem OMA.solution : type_of% @OMA.S_mo_253087.main :=
  OMA.P_mo_253087.solution
