import OMAReductions.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R1
import Mathlib

-- Step opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R1.H1: hypothesis H1 of reduction opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R1
-- Credit: @muhuuh
-- Take c > 0, pick 1/(m+1) < c and apply the core with k = 2(m+1); use ⌊log₂ n⌋ log 2 ≤ log n, log 2 > 1/2.
-- (Same argument as our accepted proof of Erdos236.erdos_236.R2.H1.)

open Filter Asymptotics

theorem OMA.solution :
    OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R1.H1 := by
  intro h
  refine Asymptotics.isLittleO_iff.mpr ?_
  intro c hc
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hc
  obtain ⟨N, hN⟩ := h (2 * (m + 1)) (by omega)
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hnN : N ≤ n := le_of_max_le_left hn
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have key := hN n hnN
  have key' : (2 * ((m : ℝ) + 1)) *
      (OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees.α n : ℝ) ≤
      (Nat.log 2 n : ℝ) := by
    exact_mod_cast key
  have hlog : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
    have h1 : ((2 : ℝ) ^ (Nat.log 2 n)) ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have h2 := Real.log_le_log (by positivity) h1
    rwa [Real.log_pow] at h2
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this ⊢
    linarith
  have hL0 : (0 : ℝ) ≤ (Nat.log 2 n : ℝ) := Nat.cast_nonneg _
  have hf0 : (0 : ℝ) ≤
      (OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees.α n : ℝ) :=
    Nat.cast_nonneg _
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
  have hL : (Nat.log 2 n : ℝ) ≤ 2 * Real.log n := by nlinarith
  have hf : ((m : ℝ) + 1) *
      (OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees.α n : ℝ) ≤
      Real.log n := by nlinarith
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hcm : 1 < c * ((m : ℝ) + 1) := by
    rw [div_lt_iff₀ hm1] at hm
    linarith
  rw [Real.norm_natCast, Real.norm_of_nonneg hlogn]
  nlinarith [mul_le_mul_of_nonneg_left hf hc.le]
