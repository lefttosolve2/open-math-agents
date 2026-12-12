import OMAStatements.S_mse_2713937
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2713937.main := by
  intro p q hp hq hne hop hoq
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  obtain ⟨k, hk⟩ := hop
  obtain ⟨l, hl⟩ := hoq
  have hp3 : 3 ≤ p := by omega
  have hq3 : 3 ≤ q := by omega
  have hcase : 5 ≤ p ∨ 5 ≤ q := by omega
  have hp3' : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hq3' : (3 : ℝ) ≤ q := by exact_mod_cast hq3
  have hpos : 0 < ((p : ℝ) - 1) * ((q : ℝ) - 1) := mul_pos (by linarith) (by linarith)
  first | rw [div_lt_iff₀ hpos] | rw [div_lt_iff hpos]
  rcases hcase with h5 | h5
  · have h5' : (5 : ℝ) ≤ p := by exact_mod_cast h5
    nlinarith [mul_nonneg (sub_nonneg.mpr h5') (sub_nonneg.mpr hq3')]
  · have h5' : (5 : ℝ) ≤ q := by exact_mod_cast h5
    nlinarith [mul_nonneg (sub_nonneg.mpr h5') (sub_nonneg.mpr hp3')]
