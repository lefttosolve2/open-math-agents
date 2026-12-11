import OMAStatements.S_mse_2894416
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2894416.main := by
  intro b h
  by_contra hb
  have hpos : 0 < |b| := abs_pos.mpr hb
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / |b|)
  have hn0 : 0 < n := by
    have h1 : (0 : ℝ) < n := lt_trans (one_div_pos.mpr hpos) hn
    exact_mod_cast h1
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  have h1 : |b| * n < 1 := by
    have := h n hn0
    rwa [lt_div_iff₀ hnr] at this
  have h2 : 1 < n * |b| := by
    rwa [div_lt_iff₀ hpos] at hn
  linarith [mul_comm (|b|) (n : ℝ)]
