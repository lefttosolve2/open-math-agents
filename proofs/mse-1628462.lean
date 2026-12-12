import OMAStatements.S_mse_1628462
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1628462.main := by
  intro n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hne : (n : ℝ) ≠ 0 := hn'.ne'
  obtain ⟨x, hxd⟩ : ∃ x : ℝ, x = 1 / ((n : ℝ) + 1) := ⟨_, rfl⟩
  rw [← hxd]
  have hx : x * ((n : ℝ) + 1) = 1 := by rw [hxd]; exact one_div_mul_cancel (by positivity)
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have key : Real.exp x * (1 - x) ≤ 1 := by
    calc Real.exp x * (1 - x) ≤ Real.exp x * Real.exp (-x) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = 1 := h2
  have h3 : Real.exp x * n ≤ n + 1 := by
    calc Real.exp x * n = Real.exp x * (1 - x) * ((n : ℝ) + 1) := by linear_combination (Real.exp x) * hx
      _ ≤ 1 * ((n : ℝ) + 1) := mul_le_mul_of_nonneg_right key (by positivity)
      _ = n + 1 := one_mul _
  have h4 : Real.exp x ≤ ((n : ℝ) + 1) / n := (le_div_iff₀ hn').mpr h3
  have h5 : ((n : ℝ) + 1) / n = 1 + 1 / n := by rw [add_div, div_self hne]
  linarith
