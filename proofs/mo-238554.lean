import OMAStatements.S_mo_238554

namespace OMA.P_mo_238554
open OMA.S_mo_238554 MeasureTheory Set

theorem solution : ∀ (n m : ℕ), 0 < m →
    (∫ x : ℝ in Ioi 0, x ^ n * (Real.exp (-x)) ^ m) =
      (n.factorial : ℝ) / (m : ℝ) ^ (n + 1) := by
  intro n m hm
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hmne : (m : ℝ) ≠ 0 := ne_of_gt hmpos
  have hrew : (fun x : ℝ => x ^ n * (Real.exp (-x)) ^ m) =
      fun x : ℝ => ((m : ℝ) ^ n)⁻¹ * (((m : ℝ) * x) ^ n * Real.exp (-((m : ℝ) * x))) := by
    ext x
    rw [← Real.exp_nat_mul, mul_pow]
    have h1 : (m : ℝ) * -x = -((m : ℝ) * x) := by ring
    rw [h1]
    field_simp [hmne]
  rw [hrew, MeasureTheory.integral_const_mul]
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun u : ℝ => u ^ n * Real.exp (-u)) 0 hmpos
  rw [mul_zero] at hsub
  rw [hsub]
  have hgamma : (∫ u : ℝ in Ioi 0, u ^ n * Real.exp (-u)) = (n.factorial : ℝ) := by
    have h1 := Real.Gamma_eq_integral (show (0 : ℝ) < (n : ℝ) + 1 by positivity)
    have h2 : Real.Gamma ((n : ℝ) + 1) = (n.factorial : ℝ) := Real.Gamma_nat_eq_factorial n
    rw [← h2, h1]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    have hpow : u ^ (((n : ℝ) + 1) - 1) = u ^ n := by
      rw [add_sub_cancel_right, Real.rpow_natCast]
    dsimp only
    rw [hpow, mul_comm]
  rw [hgamma, smul_eq_mul, pow_succ]
  field_simp [hmne]

end OMA.P_mo_238554

theorem OMA.solution : type_of% @OMA.S_mo_238554.main := OMA.P_mo_238554.solution
