import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R3_H2_R1_H2_R1

-- Step H1 of reduction Erdos142.erdos_142.variants.lower.R4.H1.R6.H2.R3.H2.R1.H2.R1
-- (merged reduction in lefttosolve2/open-math-agents, PR 78899, author weed1231).
-- Content: for every real C and every delta > 0, eventually in p,
--   C * p / (log p) ^ (1 + 2 delta) <= p / (log p) ^ (1 + delta),
-- because (log p) ^ delta tends to infinity.
-- Credit: @pju-hoge

open Filter Topology

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R3_H2_R1_H2_R1.H1 := by
  intro C δ hδ
  have hpow : Tendsto (fun p : ℕ => Real.log (p : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hpow.eventually_ge_atTop C, eventually_ge_atTop 2] with p hC hp2
  have hp : (0 : ℝ) < (p : ℝ) := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    linarith
  have hL : 0 < Real.log (p : ℝ) := Real.log_pos (by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    linarith)
  have hLd : 0 < Real.log (p : ℝ) ^ δ := Real.rpow_pos_of_pos hL δ
  have hLa : 0 < Real.log (p : ℝ) ^ (1 + δ) := Real.rpow_pos_of_pos hL _
  have hsplit : Real.log (p : ℝ) ^ (1 + 2 * δ)
      = Real.log (p : ℝ) ^ (1 + δ) * Real.log (p : ℝ) ^ δ := by
    rw [← Real.rpow_add hL]
    congr 1
    ring
  rw [hsplit, div_le_div_iff₀ (by positivity) hLa]
  have hpos : (0 : ℝ) ≤ (p : ℝ) * Real.log (p : ℝ) ^ (1 + δ) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hC hpos
  calc C * (p : ℝ) * Real.log (p : ℝ) ^ (1 + δ)
      = C * ((p : ℝ) * Real.log (p : ℝ) ^ (1 + δ)) := by ring
    _ ≤ Real.log (p : ℝ) ^ δ * ((p : ℝ) * Real.log (p : ℝ) ^ (1 + δ)) := hmul
    _ = (p : ℝ) * (Real.log (p : ℝ) ^ (1 + δ) * Real.log (p : ℝ) ^ δ) := by ring
