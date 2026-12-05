import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R3

-- Step Erdos142.erdos_142.variants.lower.R3.H2.R1.H2.R3.H3: hypothesis H3 of reduction Erdos142.erdos_142.variants.lower.R3.H2.R1.H2.R3
-- Credit: @bIackr0se

open Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R3.H3 := by
  intro β A hβ hβ1 hA
  set T : ℝ := (2 * A) ^ (1 / (1 - β)) with hT
  have hT0 : 0 ≤ T := rpow_nonneg (by linarith) _
  refine ⟨A * T, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hxβ0 : 0 ≤ x ^ β := rpow_nonneg hx0.le _
  by_cases h : x ≤ T
  · have hle : x ^ β ≤ x := by
      calc x ^ β ≤ x ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le (by linarith) hβ1.le
        _ = x := rpow_one x
    nlinarith
  · have h : T < x := not_le.mp h
    have hpow : T ^ (1 - β) = 2 * A := by
      rw [hT, ← rpow_mul (by linarith)]
      have : 1 / (1 - β) * (1 - β) = 1 :=
        one_div_mul_cancel (show (0:ℝ) < 1 - β by linarith).ne'
      rw [this, rpow_one]
    have hmono : 2 * A ≤ x ^ (1 - β) := by
      rw [← hpow]
      exact rpow_le_rpow hT0 h.le (by linarith)
    have hsplit : x = x ^ β * x ^ (1 - β) := by
      rw [← rpow_add hx0]
      simp
    have hD : 0 ≤ A * T := mul_nonneg hA.le hT0
    have key : A * x ^ β * 2 ≤ x := by
      calc A * x ^ β * 2 = x ^ β * (2 * A) := by ring
        _ ≤ x ^ β * x ^ (1 - β) := mul_le_mul_of_nonneg_left hmono hxβ0
        _ = x := hsplit.symm
    linarith
