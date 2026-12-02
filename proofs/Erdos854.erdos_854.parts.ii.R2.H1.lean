import OMAReductions.R_Erdos854_erdos_854_parts_ii_R2
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Erdos854_erdos_854_parts_ii_R2.H1 := by
  rintro ⟨m, hm, h⟩
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨(m : ℝ)⁻¹, inv_pos.mpr hmR, ?_⟩
  filter_upwards [h] with k hk
  have hk' : (Erdos854.maxGap (Erdos854.kthPrimorial k) : ℝ) ≤
      (m : ℝ) * ((Erdos854.gapSet (Erdos854.kthPrimorial k)).card : ℝ) := by
    exact_mod_cast hk
  rw [inv_mul_le_iff₀ hmR]
  exact hk'
