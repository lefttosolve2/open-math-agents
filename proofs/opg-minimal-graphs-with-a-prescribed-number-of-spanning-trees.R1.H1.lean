import OMAReductions.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R1
import Mathlib

open OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees Filter

theorem OMA.solution : OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R1.H1 := by
  intro hcore
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (by positivity : 0 < c / 2)
  obtain ⟨N, hN⟩ := hcore (m + 1) (Nat.succ_pos m)
  rw [eventually_atTop]
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hb := hN n (le_trans (le_max_left _ _) hn)
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn1
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  set L : ℕ := Nat.log 2 n with hL
  have hpowL : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hLlog : (L : ℝ) * Real.log 2 ≤ Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hpowL)
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hL2 : (L : ℝ) ≤ 2 * Real.log n := by nlinarith
  have hb' : ((m : ℝ) + 1) * (α n : ℝ) ≤ (L : ℝ) := by exact_mod_cast hb
  have hk0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hkc : 2 < ((m : ℝ) + 1) * c := by
    have := (div_lt_iff₀ hk0).mp hm
    linarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hlog0]
  have hA0 : (0 : ℝ) ≤ (α n : ℝ) := Nat.cast_nonneg _
  have h1 : ((m : ℝ) + 1) * (α n : ℝ) ≤ ((m : ℝ) + 1) * (c * Real.log n) := by nlinarith
  exact le_of_mul_le_mul_left h1 hk0
