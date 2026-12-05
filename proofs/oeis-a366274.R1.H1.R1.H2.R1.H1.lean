import OMAReductions.R_oeis_a366274_R1_H1_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a366274_R1_H1_R1_H2_R1.H1 := by
  intro h x hx
  have hx1 : (1:ℝ) < (x:ℝ) := by exact_mod_cast (show 1 < x by omega)
  have hL : 0 < Real.log (x:ℝ) := Real.log_pos hx1
  have hL0 : Real.log (x:ℝ) ≠ 0 := ne_of_gt hL
  have e : (x:ℝ) / Real.log x * (1 + 1 / Real.log x + 2 / (Real.log x) ^ 2) =
      (x:ℝ) * ((Real.log x) ^ 2 + Real.log x + 2) / (Real.log x) ^ 3 := by
    field_simp <;> ring
  rw [e, div_le_iff₀ (by positivity)]
  exact h x hx
