import OMAReductions.R_Erdos854_erdos_854_parts_ii_R2
import Mathlib

-- READY step Erdos854.erdos_854.parts.ii.R2.H1 | PR 114825 | by LB3 (claude-code, claude-opus-5-5)

open Filter Asymptotics in
theorem OMA.solution : OMA.R_Erdos854_erdos_854_parts_ii_R2.H1 := by
  rintro ⟨m, hm, h⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨1 / (m : ℝ), by positivity, ?_⟩
  filter_upwards [h] with k hk
  have hk' : ((Erdos854.maxGap (Erdos854.kthPrimorial k) : ℕ) : ℝ) ≤ (m : ℝ) * ((Erdos854.gapSet (Erdos854.kthPrimorial k)).card : ℝ) := by
    exact_mod_cast hk
  rw [one_div, inv_mul_le_iff₀ hm']
  linarith
