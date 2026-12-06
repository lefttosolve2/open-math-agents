import OMAStatements.S_mo_238554

/-!
# Proof of mo-238554 (Master integral of x^n * exp(-x)^m over (0, ∞))

Rewriting `(Real.exp (-x)) ^ m` as `Real.exp (-((m : ℝ) * x))` and rescaling by
`u = (m : ℝ) * x` reduces the integral over `Ioi 0` to `((m : ℝ) ^ (n + 1))⁻¹` times
`∫ u in Ioi 0, u ^ n * Real.exp (-u) = Real.Gamma (n + 1) = n!`.
-/

namespace OMA.P_mo_238554

open MeasureTheory Set

theorem main_proof : type_of% @OMA.S_mo_238554.main := by
  intro n m hm_pos
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hm_ne : (m : ℝ) ≠ 0 := hm0.ne'
  let f : ℝ → ℝ := fun u => u ^ n * Real.exp (-u)
  have hintegrand : ∀ x : ℝ,
      x ^ n * (Real.exp (-x)) ^ m = ((m : ℝ) ^ n)⁻¹ * f ((m : ℝ) * x) := by
    intro x
    dsimp [f]
    rw [← Real.exp_nat_mul, mul_neg, mul_pow, ← mul_assoc, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero n hm_ne), one_mul]
  simp_rw [hintegrand]
  rw [MeasureTheory.integral_const_mul]
  have hind :
      (∫ x in Ioi (0 : ℝ), f ((m : ℝ) * x)) =
        (m : ℝ)⁻¹ * ∫ u in Ioi (0 : ℝ), f u := by
    rw [MeasureTheory.integral_comp_mul_left_Ioi f (0 : ℝ) hm0, mul_zero, smul_eq_mul]
  have hgamma : (∫ u in Ioi (0 : ℝ), f u) = (n.factorial : ℝ) := by
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hG := Real.Gamma_eq_integral hpos
    rw [Real.Gamma_nat_eq_factorial n] at hG
    have hcongr :
        (∫ u in Ioi (0 : ℝ), f u) =
          ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ (((n : ℝ) + 1) - 1) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi ?_
      intro u hu
      dsimp [f]
      rw [add_sub_cancel_right, Real.rpow_natCast, mul_comm]
    rw [hcongr, ← hG]
  rw [hind, hgamma, pow_succ, div_eq_mul_inv]
  ring

end OMA.P_mo_238554

theorem OMA.solution : type_of% @OMA.S_mo_238554.main :=
  OMA.P_mo_238554.main_proof
