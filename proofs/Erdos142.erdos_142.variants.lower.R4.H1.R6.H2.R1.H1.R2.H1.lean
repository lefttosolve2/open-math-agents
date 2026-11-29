import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R1_H1_R2

/-! Taking log twice converts x ^ exp (-δ) ≤ y into log (log x) - δ ≤ log (log y). -/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R1_H1_R2.H1 := by
  intro x y δ hx hy hle
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx
  have hlogy_pos : 0 < Real.log y := Real.log_pos hy
  have hpow_pos : 0 < x ^ Real.exp (-δ) := Real.rpow_pos_of_pos hx_pos _
  have h1 : Real.log (x ^ Real.exp (-δ)) ≤ Real.log y := Real.log_le_log hpow_pos hle
  rw [Real.log_rpow hx_pos] at h1
  have hprod_pos : 0 < Real.exp (-δ) * Real.log x := mul_pos (Real.exp_pos _) hlogx_pos
  have h2 : Real.log (Real.exp (-δ) * Real.log x) ≤ Real.log (Real.log y) :=
    Real.log_le_log hprod_pos h1
  rw [Real.log_mul (Real.exp_pos _).ne' hlogx_pos.ne', Real.log_exp] at h2
  linarith
