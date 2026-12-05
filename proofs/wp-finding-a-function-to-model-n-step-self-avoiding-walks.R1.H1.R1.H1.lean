import OMAReductions.R_wp_finding_a_function_to_model_n_step_self_avoiding_walks_R1_H1_R1

open Filter
open OMA.S_wp_finding_a_function_to_model_n_step_self_avoiding_walks

theorem OMA.solution :
    OMA.R_wp_finding_a_function_to_model_n_step_self_avoiding_walks_R1_H1_R1.H1 := by
  intro h ε hε
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (1 / ε)
  set m : ℕ := max 3 m₀
  have hm3 : 3 ≤ m := le_max_left 3 m₀
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_gt : 1 / ε < (m : ℝ) := lt_of_lt_of_le hm₀ (by exact_mod_cast le_max_right 3 m₀)
  have hm_eps : 1 / (m : ℝ) < ε := by
    rw [div_lt_iff₀ hm_pos]
    have h1 := (div_lt_iff₀ hε).mp hm_gt
    linarith
  obtain ⟨N, hN⟩ := h m hm3
  rw [Filter.eventually_atTop]
  refine ⟨max N 2, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left N 2) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right N 2) hn
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  set L : ℝ :=
    sInf { x : ℝ | ∃ k : ℕ, 0 < k ∧ x = Real.log (walkCount k : ℝ) / (k : ℝ) }
  have hineq := hN n hnN
  have hlhs_pos : 0 < (n : ℝ) ^ (11 * m - 32) * Real.exp L ^ (32 * m * n) := by
    positivity
  have hlog_le := Real.log_le_log hlhs_pos hineq
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_exp] at hlog_le
  have hcast_sub : ((11 * m - 32 : ℕ) : ℝ) = 11 * (m : ℝ) - 32 := by
    have h32 : 32 ≤ 11 * m := by omega
    rw [Nat.cast_sub h32]
    push_cast
    ring
  rw [hcast_sub] at hlog_le
  push_cast at hlog_le
  rw [le_div_iff₀ hlogn]
  have hmul : (32 * (m : ℝ)) * (((11 / 32 : ℝ) - 1 / (m : ℝ)) * Real.log (n : ℝ)) ≤
      (32 * (m : ℝ)) * (Real.log (walkCount n : ℝ) - (n : ℝ) * L) := by
    have h1 : (32 * (m : ℝ)) * (((11 / 32 : ℝ) - 1 / (m : ℝ)) * Real.log (n : ℝ)) =
        (11 * (m : ℝ) - 32) * Real.log (n : ℝ) := by
      field_simp [hm_pos.ne']
    linarith
  have hstep : ((11 / 32 : ℝ) - 1 / (m : ℝ)) * Real.log (n : ℝ) ≤
      Real.log (walkCount n : ℝ) - (n : ℝ) * L :=
    le_of_mul_le_mul_left hmul (by positivity)
  nlinarith
