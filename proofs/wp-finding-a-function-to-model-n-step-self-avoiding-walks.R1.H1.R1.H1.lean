import OMAReductions.R_wp_finding_a_function_to_model_n_step_self_avoiding_walks_R1_H1_R1
import Mathlib

namespace WpSawR1H1R1H1

open Filter
open OMA.S_wp_finding_a_function_to_model_n_step_self_avoiding_walks

private theorem solve_H1 :
    OMA.R_wp_finding_a_function_to_model_n_step_self_avoiding_walks_R1_H1_R1.H1 := by
  intro hcore ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  let m : ℕ := k + 3
  have hm3 : 3 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_lt : (1 : ℝ) / (m : ℝ) < ε := by
    have hle : (1 : ℝ) / (m : ℝ) ≤ 1 / ((k : ℝ) + 1) := by
      gcongr
      have : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show k + 1 ≤ m by omega)
      exact this
    linarith
  obtain ⟨N, hN⟩ := hcore m hm3
  rw [eventually_atTop]
  refine ⟨max N 2, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  set L : ℝ := sInf { x : ℝ | ∃ k : ℕ, 0 < k ∧ x = Real.log (walkCount k : ℝ) / (k : ℝ) }
  have hbound : (n : ℝ) ^ (11 * m - 32) * Real.exp L ^ (32 * m * n) ≤
      (walkCount n : ℝ) ^ (32 * m) := hN n hnN
  have hlhs_pos : 0 < (n : ℝ) ^ (11 * m - 32) * Real.exp L ^ (32 * m * n) := by positivity
  have hlog_le : Real.log ((n : ℝ) ^ (11 * m - 32) * Real.exp L ^ (32 * m * n)) ≤
      Real.log ((walkCount n : ℝ) ^ (32 * m)) :=
    Real.log_le_log hlhs_pos hbound
  rw [Real.log_mul (pow_pos hn_pos _).ne' (pow_pos (Real.exp_pos L) _).ne',
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_exp] at hlog_le
  have hsub_cast : ((11 * m - 32 : ℕ) : ℝ) = 11 * (m : ℝ) - 32 := by
    rw [Nat.cast_sub (by omega : 32 ≤ 11 * m)]
    push_cast
    ring
  rw [hsub_cast] at hlog_le
  push_cast at hlog_le
  have hden_pos : 0 < 32 * (m : ℝ) * Real.log (n : ℝ) := by positivity
  have h1 : (11 / 32 - 1 / (m : ℝ)) ≤
      (Real.log (walkCount n : ℝ) - (n : ℝ) * L) / Real.log (n : ℝ) := by
    rw [le_div_iff₀ hlogn_pos]
    have hmul : (11 / 32 - 1 / (m : ℝ)) * Real.log (n : ℝ) * (32 * (m : ℝ)) ≤
        (Real.log (walkCount n : ℝ) - (n : ℝ) * L) * (32 * (m : ℝ)) := by
      have hid : (11 / 32 - 1 / (m : ℝ)) * Real.log (n : ℝ) * (32 * (m : ℝ)) =
          (11 * (m : ℝ) - 32) * Real.log (n : ℝ) := by
        field_simp [hm_pos.ne']
      rw [hid]
      linarith
    exact le_of_mul_le_mul_right hmul (by positivity : (0 : ℝ) < 32 * (m : ℝ))
  linarith

end WpSawR1H1R1H1

theorem OMA.solution :
    OMA.R_wp_finding_a_function_to_model_n_step_self_avoiding_walks_R1_H1_R1.H1 :=
  WpSawR1H1R1H1.solve_H1
