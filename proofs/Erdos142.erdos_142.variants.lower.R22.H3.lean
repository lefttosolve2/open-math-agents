import OMAReductions.R_Erdos142_erdos_142_variants_lower_R22
import Mathlib

/-! The constant `1` is `o(N / log N)`, because `log N / N → 0`. -/

open Asymptotics Filter Topology

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R22.H3 := by
  show (fun _ : ℕ => (1 : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) / Real.log (N : ℝ))
  have hT : Tendsto (fun N : ℕ => Real.log (N : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  rw [isLittleO_iff]
  intro c hc
  filter_upwards [hT.eventually (gt_mem_nhds hc), eventually_gt_atTop (1 : ℕ)] with N hN hLarge
  have hOne : 1 < (N : ℝ) := by exact_mod_cast hLarge
  have hPos : 0 < Real.log (N : ℝ) := Real.log_pos hOne
  have hNat : 0 < (N : ℝ) := zero_lt_one.trans hOne
  rw [norm_one, Real.norm_of_nonneg (by positivity), ← mul_div_assoc, le_div_iff₀ hPos]
  have := (div_lt_iff₀ hNat).mp hN
  linarith
