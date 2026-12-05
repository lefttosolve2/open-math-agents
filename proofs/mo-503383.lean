import OMAStatements.S_mo_503383

namespace OMA.P_mo_503383

open OMA.S_mo_503383

theorem solution : type_of% @OMA.S_mo_503383.main := by
  intro A _ _ _ X Y
  -- Helper: second derivative of (t ↦ exp(t • U) * exp(t • V))!
  have hpair : ∀ (U V : A),
      let g : ℝ → A := fun t => NormedSpace.exp (t • U) * NormedSpace.exp (t • V)
      let g' : ℝ → A := fun t =>
        (NormedSpace.exp (t • U) * U) * NormedSpace.exp (t • V) +
          NormedSpace.exp (t • U) * (NormedSpace.exp (t • V) * V)
      (∀ t : ℝ, HasDerivAt g (g' t) t) ∧
      HasDerivAt g' ((U * U + U * V) + (U * V + V * V)) 0 := by
    intro U V
    refine ⟨fun t => (hasDerivAt_exp_smul_const U t).mul (hasDerivAt_exp_smul_const V t), ?_⟩
    have hU0 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • U)) U 0 := by
      simpa using hasDerivAt_exp_smul_const U (0 : ℝ)
    have hV0 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • V)) V 0 := by
      simpa using hasDerivAt_exp_smul_const V (0 : ℝ)
    have h1 : HasDerivAt (fun t : ℝ => (NormedSpace.exp (t • U) * U) * NormedSpace.exp (t • V))
        (U * U + U * V) 0 := by
      have ha : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • U) * U) (U * U) 0 :=
        hU0.mul_const U
      exact (ha.mul hV0).congr_deriv (by simp [zero_smul, NormedSpace.exp_zero])
    have h2 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • U) * (NormedSpace.exp (t • V) * V))
        (U * V + V * V) 0 := by
      have hb : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • V) * V) (V * V) 0 :=
        hV0.mul_const V
      exact (hU0.mul hb).congr_deriv (by simp [zero_smul, NormedSpace.exp_zero])
    exact h1.add h2
  let u : ℝ → A := fun t => NormedSpace.exp (t • X) * NormedSpace.exp (t • Y)
  let u' : ℝ → A := fun t =>
    (NormedSpace.exp (t • X) * X) * NormedSpace.exp (t • Y) +
      NormedSpace.exp (t • X) * (NormedSpace.exp (t • Y) * Y)
  let v : ℝ → A := fun t => NormedSpace.exp (t • (-X)) * NormedSpace.exp (t • (-Y))
  let v' : ℝ → A := fun t =>
    (NormedSpace.exp (t • (-X)) * (-X)) * NormedSpace.exp (t • (-Y)) +
      NormedSpace.exp (t • (-X)) * (NormedSpace.exp (t • (-Y)) * (-Y))
  have ⟨hu1, hu2⟩ := hpair X Y
  have ⟨hv1, hv2⟩ := hpair (-X) (-Y)
  have hfun : (fun t : ℝ => NormedSpace.exp (t • X) * NormedSpace.exp (t • Y) *
      NormedSpace.exp ((-t) • X) * NormedSpace.exp ((-t) • Y)) = fun t => u t * v t := by
    ext t
    simp only [u, v, neg_smul, smul_neg, mul_assoc]
  rw [hfun, iteratedDeriv_succ, iteratedDeriv_one]
  have hderiv1 : deriv (fun t : ℝ => u t * v t) = fun t => u' t * v t + u t * v' t := by
    ext t
    exact ((hu1 t).mul (hv1 t)).deriv
  rw [hderiv1]
  have hu0 : u 0 = 1 := by simp [u]
  have hv0 : v 0 = 1 := by simp [v]
  have hu'0 : u' 0 = X + Y := by simp [u']
  have hv'0 : v' 0 = -X + -Y := by simp [v']
  have h1 : HasDerivAt (fun t => u' t * v t)
      (((X * X + X * Y) + (X * Y + Y * Y)) * 1 + (X + Y) * (-X + -Y)) 0 :=
    (hu2.mul (hv1 0)).congr_deriv (by simp [u', v, v', zero_smul, NormedSpace.exp_zero])
  have h2 : HasDerivAt (fun t => u t * v' t)
      ((X + Y) * (-X + -Y) + 1 * (((-X) * (-X) + (-X) * (-Y)) + ((-X) * (-Y) + (-Y) * (-Y)))) 0 :=
    ((hu1 0).mul hv2).congr_deriv (by simp [u, u', v', zero_smul, NormedSpace.exp_zero])
  have h12 := (h1.fun_add h2).deriv
  rw [h12]
  simp only [mul_one, one_mul, neg_mul, mul_neg, neg_neg, two_smul]
  noncomm_ring

end OMA.P_mo_503383

theorem OMA.solution : type_of% @OMA.S_mo_503383.main :=
  OMA.P_mo_503383.solution
