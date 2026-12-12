import OMAStatements.S_mse_1562459
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1562459.main := by
  have hup : ∀ n : ℕ, (1 + 1 / (n : ℝ) ^ 2) ^ n ≤ Real.exp (1 / (n : ℝ)) := by
    intro n
    have h1 : 1 + 1 / (n : ℝ) ^ 2 ≤ Real.exp (1 / (n : ℝ) ^ 2) := by
      linarith [Real.add_one_le_exp (1 / (n : ℝ) ^ 2)]
    have h2 : (1 + 1 / (n : ℝ) ^ 2) ^ n ≤ Real.exp (1 / (n : ℝ) ^ 2) ^ n :=
      pow_le_pow_left₀ (by positivity) h1 n
    rw [← Real.exp_nat_mul] at h2
    have h3 : (n : ℝ) * (1 / (n : ℝ) ^ 2) ≤ 1 / (n : ℝ) := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h
        simp
      · have hn : (0 : ℝ) < n := by exact_mod_cast h
        rw [le_div_iff₀ hn]
        have : (n : ℝ) * (1 / (n : ℝ) ^ 2) * n = 1 := by
          field_simp
        linarith
    exact h2.trans (Real.exp_le_exp.mpr h3)
  have hlow : ∀ n : ℕ, 1 ≤ (1 + 1 / (n : ℝ) ^ 2) ^ n := fun n =>
    one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  have he : Filter.Tendsto (fun n : ℕ => Real.exp (1 / (n : ℝ))) Filter.atTop (nhds 1) := by
    have h := (Real.continuous_exp.tendsto 0).comp tendsto_one_div_atTop_nhds_zero_nat
    rw [Real.exp_zero] at h
    exact h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he hlow hup
