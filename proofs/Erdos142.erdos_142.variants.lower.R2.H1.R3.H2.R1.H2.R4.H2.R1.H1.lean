import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H2_R4_H2_R1

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R3.H2.R1.H2.R4.H2.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R2.H1.R3.H2.R1.H2.R4.H2.R1
-- Credit: @LK46DPA
-- H1 := ∀ C c A : ℝ, 0 < c → 0 < A → ∀ᶠ j : ℕ in atTop,     C * (2 : ℝ) ^ j * Real.exp (-c * Real.log (j : ℝ) ^ A) ≤       (2 : ℝ) ^ j * Real.exp (-(c / 2) * Real.log (j : ℝ) ^ A)

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H2_R4_H2_R1.H1 := by
  intro C c A hc hA
  by_cases hC : C ≤ 0
  · refine Filter.Eventually.of_forall fun j => ?_
    have h1 : C * (2 : ℝ) ^ j * Real.exp (-c * Real.log (j : ℝ) ^ A) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hC (by positivity))
        (Real.exp_pos _).le
    have h2 : 0 ≤ (2 : ℝ) ^ j * Real.exp (-(c / 2) * Real.log (j : ℝ) ^ A) := by positivity
    exact le_trans h1 h2
  · have hCpos : 0 < C := lt_of_not_ge hC
    have htend : Filter.Tendsto (fun j : ℕ => Real.log (j : ℝ) ^ A) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop hA).comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hev : ∀ᶠ j : ℕ in Filter.atTop, Real.log C / (c / 2) ≤ Real.log (j : ℝ) ^ A :=
      htend.eventually_ge_atTop _
    filter_upwards [hev] with j hj
    have hlogC : Real.log C ≤ (c / 2) * Real.log (j : ℝ) ^ A := by
      rwa [div_le_iff₀ (by linarith), mul_comm] at hj
    have hC_le : C ≤ Real.exp ((c / 2) * Real.log (j : ℝ) ^ A) := by
      calc C = Real.exp (Real.log C) := (Real.exp_log hCpos).symm
        _ ≤ Real.exp ((c / 2) * Real.log (j : ℝ) ^ A) := Real.exp_le_exp.mpr hlogC
    calc C * (2 : ℝ) ^ j * Real.exp (-c * Real.log (j : ℝ) ^ A)
        ≤ Real.exp ((c / 2) * Real.log (j : ℝ) ^ A) * (2 : ℝ) ^ j *
            Real.exp (-c * Real.log (j : ℝ) ^ A) := by
          gcongr
      _ = (2 : ℝ) ^ j * (Real.exp ((c / 2) * Real.log (j : ℝ) ^ A) *
            Real.exp (-c * Real.log (j : ℝ) ^ A)) := by ring
      _ = (2 : ℝ) ^ j * Real.exp (-(c / 2) * Real.log (j : ℝ) ^ A) := by
          rw [← Real.exp_add]; congr 2; ring

