import OMAReductions.R_Green16_zhao_question_R1
import Mathlib

open Finset Real Filter Topology

theorem OMA.solution : OMA.R_Green16_zhao_question_R1.H1 := by
  intro hcore
  set g : ℕ → ℕ := Green16.g with hg
  refine ⟨fun N => max 0 (1 / 3 - Real.log (g N) / Real.log N), ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
    obtain ⟨N₀, hN⟩ := hcore j
    refine ⟨max N₀ 2, fun N hN2 => ?_⟩
    obtain ⟨h1, h2⟩ := hN N (le_of_max_le_left hN2)
    have hn2 : 2 ≤ N := le_of_max_le_right hN2
    have hnR : (2 : ℝ) ≤ N := by exact_mod_cast hn2
    have hln : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
    have hgR : (1 : ℝ) ≤ g N := by exact_mod_cast h1
    have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have l : ((j : ℝ) + 1) * Real.log N ≤ (3 * ((j : ℝ) + 1)) * Real.log (g N) + 3 * Real.log N := by
      have a : (N : ℝ) ^ (j + 1) ≤ ((g N : ℝ)) ^ (3 * (j + 1)) * (N : ℝ) ^ 3 := by exact_mod_cast h2
      have b := Real.log_le_log (by positivity) a
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
        Real.log_pow] at b
      push_cast at b
      linarith
    have hK : (0 : ℝ) < 3 * ((j : ℝ) + 1) * Real.log N := by positivity
    have hlow : 1 / 3 - 1 / ((j : ℝ) + 1) ≤ Real.log (g N) / Real.log N := by
      rw [le_div_iff₀ hln]
      have e : (1 / 3 - 1 / ((j : ℝ) + 1)) * Real.log N =
          (((j : ℝ) + 1) * Real.log N - 3 * Real.log N) / (3 * ((j : ℝ) + 1)) := by
        field_simp
      rw [e, div_le_iff₀ (by positivity)]
      linarith
    have h0 : 0 ≤ max 0 (1 / 3 - Real.log (g N) / Real.log N) := le_max_left _ _
    have hle : max 0 (1 / 3 - Real.log (g N) / Real.log N) ≤ 1 / ((j : ℝ) + 1) :=
      max_le (by positivity) (by linarith)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
    linarith
  · obtain ⟨N₀, hN⟩ := hcore 0
    rw [Filter.eventually_atTop]
    refine ⟨max N₀ 2, fun N hN2 => ?_⟩
    obtain ⟨h1, -⟩ := hN N (le_of_max_le_left hN2)
    have hn2 : 2 ≤ N := le_of_max_le_right hN2
    have hnR : (2 : ℝ) ≤ N := by exact_mod_cast hn2
    have hln : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
    have hgR : (0 : ℝ) < g N := by exact_mod_cast h1
    have hid : (N : ℝ) ^ (Real.log (g N) / Real.log N) = g N := by
      rw [Real.rpow_def_of_pos (by linarith), mul_div_cancel₀ _ hln.ne', Real.exp_log hgR]
    show (N : ℝ) ^ (1 / 3 - max 0 (1 / 3 - Real.log (g N) / Real.log N)) ≤ g N
    conv_rhs => rw [← hid]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    have := le_max_right 0 (1 / 3 - Real.log (g N) / Real.log N)
    linarith
