import OMAStatements.S_mse_1917113
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1917113.main := by
  rintro ⟨L, hL⟩
  rw [Metric.tendsto_atTop] at hL
  obtain ⟨N, hN⟩ := hL (1 / 2) (by norm_num)
  have h1 := hN (2 * N + 2) (by omega)
  have h2 := hN (2 * N + 3) (by omega)
  simp only [Real.dist_eq] at h1 h2
  have e1 : (-1 : ℝ) ^ (2 * N + 2) = 1 := Even.neg_one_pow ⟨N + 1, by ring⟩
  have e2 : (-1 : ℝ) ^ (2 * N + 3) = -1 := Odd.neg_one_pow ⟨N + 1, by ring⟩
  rw [e1] at h1
  rw [e2] at h2
  have p1 : 0 < 1 / ((2 * N + 2 : ℕ) : ℝ) := by positivity
  have p2 : 1 / ((2 * N + 3 : ℕ) : ℝ) ≤ 1 / 3 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 3 ≤ 2 * N + 3 by omega))
  rw [abs_lt] at h1 h2
  obtain ⟨_, h1b⟩ := h1
  obtain ⟨h2a, _⟩ := h2
  linarith
