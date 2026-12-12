import OMAStatements.S_mse_2799931
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2799931.main := by
  intro x hx
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  have hNpos : (0 : ℝ) < N := lt_trans (one_div_pos.mpr hε) hN
  have hN1 : 1 ≤ N := by
    have : 0 < N := by exact_mod_cast hNpos
    omega
  refine ⟨N, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans hN1 hn
  rw [Real.dist_eq, abs_sub_comm]
  have h := hx N n hN1 hn1
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le hNpos hnN
  have h2 : (N : ℝ) / (n : ℝ) ^ 2 ≤ 1 / N := by
    rw [div_le_div_iff₀ (pow_pos hnpos 2) hNpos]
    nlinarith
  have h3 : 1 / (N : ℝ) < ε := (one_div_lt hNpos hε).mpr hN
  linarith
