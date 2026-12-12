import OMAStatements.S_mse_4719156
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4719156.main := by
  intro a b c d hb hc hd h1 h2
  have h1' : a * c = b * b := (div_eq_div_iff hb hc).mp h1
  have h2' : b * d = c * c := (div_eq_div_iff hc hd).mp h2
  have had : a * d = b * c := by
    have hz : c * (a * d - b * c) = 0 := by linear_combination d * h1' + b * h2'
    rcases mul_eq_zero.mp hz with h | h
    · exact absurd h hc
    · linarith
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = c / d := ⟨_, rfl⟩
  have hc' : c = k * d := by rw [hk, div_mul_cancel₀ c hd]
  have hb' : b = k ^ 2 * d := by
    rw [hk, div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 2 hd)]
    linear_combination d * h2'
  have ha' : a = k ^ 3 * d := by
    rw [hk, div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 3 hd)]
    linear_combination d ^ 2 * had + c * d * h2'
  have hden : b ^ 3 + c ^ 3 + d ^ 3 ≠ 0 := by
    rw [hb', hc', show (k ^ 2 * d) ^ 3 + (k * d) ^ 3 + d ^ 3 = d ^ 3 * (k ^ 6 + k ^ 3 + 1) by ring]
    exact mul_ne_zero (pow_ne_zero 3 hd) (show (0 : ℝ) < k ^ 6 + k ^ 3 + 1 by nlinarith [sq_nonneg (k ^ 3 + 1 / 2)]).ne'
  rw [div_eq_div_iff hd hden, ha', hb', hc']
  ring
