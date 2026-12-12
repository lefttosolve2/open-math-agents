import OMAReductions.R_Erdos564_erdos_564_R2_H2_R2
import Mathlib

open Filter Combinatorics

theorem OMA.solution : OMA.R_Erdos564_erdos_564_R2_H2_R2.H1 := by
  rintro ⟨m, hm, hev⟩
  refine ⟨1 / (m : ℝ), by positivity, ?_⟩
  filter_upwards [hev] with n ⟨k, hnk, hk⟩
  refine ⟨k, ?_, hk⟩
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hnkR : (n : ℝ) ≤ (m : ℝ) * k := by exact_mod_cast hnk
  rw [one_div_mul_eq_div, div_le_iff₀ hmR]
  linarith
