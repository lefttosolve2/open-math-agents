import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1
import Mathlib

open Filter in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1.H1 := by
  intro C ε hε
  have ht : Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ (ε / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < ε / 2)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [ht.eventually_ge_atTop C, eventually_ge_atTop 3] with N hN hN3
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hA : 0 < Real.log (N : ℝ) ^ (1 + ε / 2) := Real.rpow_pos_of_pos hlog _
  have hB : 0 < Real.log (N : ℝ) ^ (ε / 2) := Real.rpow_pos_of_pos hlog _
  have e : Real.log (N : ℝ) ^ (1 + ε) =
      Real.log (N : ℝ) ^ (1 + ε / 2) * Real.log (N : ℝ) ^ (ε / 2) := by
    rw [← Real.rpow_add hlog]
    congr 1
    ring
  rw [e, div_le_div_iff₀ (mul_pos hA hB) hA]
  have hNpos : (0 : ℝ) < N := by linarith
  have h1 : C * (N : ℝ) * Real.log (N : ℝ) ^ (1 + ε / 2) ≤
      Real.log (N : ℝ) ^ (ε / 2) * (N : ℝ) * Real.log (N : ℝ) ^ (1 + ε / 2) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN hNpos.le) hA.le
  linarith
