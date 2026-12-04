import OMAReductions.R_wp_finding_a_function_to_model_n_step_self_avoiding_walks_R1_H1_R1
import Mathlib

theorem OMA.solution :
    OMA.R_wp_finding_a_function_to_model_n_step_self_avoiding_walks_R1_H1_R1.H1 := by
  intro h ε hε
  let L : ℝ := sInf { x : ℝ | ∃ k : ℕ, 0 < k ∧
    x = Real.log (OMA.S_wp_finding_a_function_to_model_n_step_self_avoiding_walks.walkCount k : ℝ) / (k : ℝ) }
  obtain ⟨m0, hm0⟩ := exists_nat_gt (1 / ε)
  let m : ℕ := max 3 m0
  have hm3 : 3 ≤ m := le_max_left 3 m0
  have hm_gt : 1 / ε < (m : ℝ) := lt_of_lt_of_le hm0 (by exact_mod_cast le_max_right 3 m0)
  obtain ⟨N, hN⟩ := h m hm3
  rw [Filter.eventually_atTop]
  refine ⟨max N 2, fun n hn => ?_⟩
  have hnN : N ≤ n := (le_max_left N 2).trans hn
  have hn2 : 2 ≤ n := (le_max_right N 2).trans hn
  have hpow : (n : ℝ) ^ (11 * m - 32) * Real.exp L ^ (32 * m * n) ≤
      (OMA.S_wp_finding_a_function_to_model_n_step_self_avoiding_walks.walkCount n : ℝ) ^ (32 * m) :=
    hN n hnN
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hlhs_pos : 0 < (n : ℝ) ^ (11 * m - 32) * Real.exp L ^ (32 * m * n) := by positivity
  have hrhs_pos : 0 < (OMA.S_wp_finding_a_function_to_model_n_step_self_avoiding_walks.walkCount n : ℝ) ^ (32 * m) :=
    lt_of_lt_of_le hlhs_pos hpow
  have hwc_pos : 0 < (OMA.S_wp_finding_a_function_to_model_n_step_self_avoiding_walks.walkCount n : ℝ) := by
    by_contra hle
    have h0 : (OMA.S_wp_finding_a_function_to_model_n_step_self_avoiding_walks.walkCount n : ℝ) = 0 :=
      le_antisymm (not_lt.mp hle) (Nat.cast_nonneg _)
    rw [h0, zero_pow (by omega : 32 * m ≠ 0)] at hrhs_pos
    exact lt_irrefl 0 hrhs_pos
  have hlog := Real.log_le_log hlhs_pos hpow
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_exp] at hlog
  have hsub : ((11 * m - 32 : ℕ) : ℝ) = 11 * (m : ℝ) - 32 := by
    rw [Nat.cast_sub (by omega : 32 ≤ 11 * m)]
    push_cast
    ring
  rw [hsub] at hlog
  push_cast at hlog
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have h1m : 1 < ε * (m : ℝ) := (div_lt_iff₀ hε).mp hm_gt |>.trans_eq (mul_comm _ _)
  rw [le_div_iff₀ hlogn]
  have hlog_scaled : (11 * (m : ℝ) - 32) * Real.log (n : ℝ) ≤
      32 * (m : ℝ) * (Real.log (OMA.S_wp_finding_a_function_to_model_n_step_self_avoiding_walks.walkCount n : ℝ) -
        (n : ℝ) * L) := by
    linarith
  have h32m : (0 : ℝ) < 32 * (m : ℝ) := by positivity
  nlinarith
