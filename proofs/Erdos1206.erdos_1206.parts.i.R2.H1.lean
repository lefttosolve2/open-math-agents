import OMAReductions.R_Erdos1206_erdos_1206_parts_i_R2
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Erdos1206_erdos_1206_parts_i_R2.H1 := by
  rintro ⟨k, hk, h⟩
  have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  refine ⟨1 / (k : ℝ), by positivity, ?_⟩
  filter_upwards [h] with N ⟨S, hS, hSid, hN⟩
  refine ⟨S, hS, hSid, ?_⟩
  have hR : (N : ℝ) ≤ (k : ℝ) * (S.card : ℝ) := by exact_mod_cast hN
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hk']
  linarith
