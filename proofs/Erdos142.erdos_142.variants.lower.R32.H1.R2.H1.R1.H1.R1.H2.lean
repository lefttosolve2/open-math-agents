import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32_H1_R2_H1_R1_H1_R1

-- Step Erdos142.erdos_142.variants.lower.R32.H1.R2.H1.R1.H1.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R32.H1.R2.H1.R1.H1.R1
-- Credit: @MatEE404
-- H2 := ∀ C D : ℝ, 0 < C → 0 < D → ∃ A c ε : ℝ, 0 < A ∧ 0 < c ∧ 0 < ε ∧     ∀ x y : ℝ, 2 ≤ x → 0 < y → y ≤ x →       x ^ 2 * Real.exp (-C * (2 + Real.log (x / y)) ^ D) ≤ y →       y ≤ A * x * Real.exp (-c * (Real.log x) ^ ε)

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R2_H1_R1_H1_R1.H2 := by
  intro C D hC hD
  have hCD : 0 < C ^ (1 / D) := Real.rpow_pos_of_pos hC _
  refine ⟨Real.exp 2, (C ^ (1 / D))⁻¹, 1 / D, Real.exp_pos 2, inv_pos.mpr hCD,
    by positivity, ?_⟩
  intro x y hx hy hyx h
  have hx0 : 0 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hLeq : Real.log (x / y) = Real.log x - Real.log y := Real.log_div hx0.ne' hy.ne'
  have hL0 : 0 ≤ Real.log (x / y) := Real.log_nonneg ((one_le_div hy).mpr hyx)
  have h2L : 0 < 2 + Real.log (x / y) := by linarith
  have hlog := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_pow] at hlog
  push_cast at hlog
  have hneg : -C * (2 + Real.log (x / y)) ^ D = -((2 + Real.log (x / y)) ^ D * C) := by ring
  have key : Real.log x / C ≤ (2 + Real.log (x / y)) ^ D := by
    rw [div_le_iff₀ hC]
    linarith
  have key2 : (Real.log x / C) ^ (1 / D) ≤ 2 + Real.log (x / y) := by
    calc (Real.log x / C) ^ (1 / D) ≤ ((2 + Real.log (x / y)) ^ D) ^ (1 / D) :=
          Real.rpow_le_rpow (by positivity) key (by positivity)
      _ = 2 + Real.log (x / y) := by
          rw [← Real.rpow_mul h2L.le, mul_one_div_cancel hD.ne', Real.rpow_one]
  rw [Real.div_rpow hlx.le hC.le] at key2
  have key3 : (C ^ (1 / D))⁻¹ * Real.log x ^ (1 / D) ≤ 2 + Real.log x - Real.log y := by
    rw [inv_mul_eq_div]
    linarith
  calc y = Real.exp (Real.log y) := (Real.exp_log hy).symm
    _ ≤ Real.exp (2 + Real.log x + -((C ^ (1 / D))⁻¹ * Real.log x ^ (1 / D))) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [Real.exp_add, Real.exp_add, Real.exp_log hx0, neg_mul]
