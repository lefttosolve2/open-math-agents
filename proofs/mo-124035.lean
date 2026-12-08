import OMAStatements.S_mo_124035

-- Problem: Is connected correlation/cumulant expansion additive?
-- Upstream: formal-conjectures statements/mo-124035.lean:0 (declaration OMA.S_mo_124035.main)
-- Credit: @shenxicao (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_124035 PowerSeries

namespace OMA

/-- The perturbation series is `v² t³` times the Gaussian moment series. -/
theorem mo124035_linear_eq (v : ℝ) :
    linearMomentSeries v = C (v ^ 2) * (X ^ 3 * momentSeries v) := by
  ext n
  rw [coeff_C_mul, coeff_X_pow_mul']
  rcases n with _ | _ | _ | j
  · simp [linearMomentSeries]
  · simp [linearMomentSeries, gaussianMoment]
  · simp [linearMomentSeries, gaussianMoment]
  · have h3 : 3 ≤ j + 3 := by omega
    rw [if_pos h3]
    simp only [linearMomentSeries, momentSeries, coeff_mk, Nat.add_sub_cancel]
    have e1 : gaussianMoment v (j + 2 + 2) = ((j + 2 : ℕ) + 1 : ℝ) * v * gaussianMoment v (j + 2) :=
      rfl
    have e2 : gaussianMoment v (j + 2) = ((j : ℕ) + 1 : ℝ) * v * gaussianMoment v j := rfl
    rw [e1, e2]
    have hf : ((j + 2).factorial : ℝ) = ((j : ℝ) + 2) * ((j : ℝ) + 1) * (j.factorial : ℝ) := by
      rw [show j + 2 = (j + 1) + 1 from rfl, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    rw [hf]
    have hj : (j.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    push_cast
    ring

theorem mo124035_const (v : ℝ) : constantCoeff (momentSeries v) ≠ 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [momentSeries, gaussianMoment]

theorem mo124035_cumulant (v : ℝ) (n : ℕ) :
    linearCumulant v n = if n = 3 then 6 * v ^ 2 else 0 := by
  have key : linearMomentSeries v * (momentSeries v)⁻¹ = C (v ^ 2) * X ^ 3 := by
    rw [mo124035_linear_eq, ← mul_assoc, mul_assoc, PowerSeries.mul_inv_cancel _ (mo124035_const v),
      mul_one]
  unfold linearCumulant
  rw [key, coeff_C_mul, coeff_X_pow]
  split_ifs with h
  · subst h; norm_num [Nat.factorial]
  · simp

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_124035.main := by
  refine ⟨fun v _ n => OMA.mo124035_cumulant v n, ?_⟩
  refine ⟨![0, 1], ![0, 1], ?_⟩
  simp [varianceTwo]
  norm_num
