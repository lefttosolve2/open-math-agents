import OMAStatements.S_mse_89799
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_89799.main := by
  refine ⟨Real.eulerMascheroniConstant, ?_⟩
  refine Real.tendsto_harmonic_sub_log.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hi : ∫ x in (1 : ℝ)..(n : ℝ), 1 / x = Real.log n := by
    rw [integral_one_div]
    · simp
    · rw [Set.uIcc_of_le hn']
      intro h0
      linarith [h0.1]
  rw [hi]
  simp [harmonic]
