import OMAReductions.R_Erdos1083_erdos_1083_R1_H2_R1

open Filter Asymptotics
open scoped EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos1083_erdos_1083_R1_H2_R1.H1 := by
  intro h d hd4 ε hε
  set m := max d (Nat.ceil (1 / ε))
  have hdm : d ≤ m := le_max_left _ _
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hm_ge : 1 / ε ≤ (m : ℝ) := le_trans (Nat.le_ceil (1 / ε)) (by exact_mod_cast le_max_right _ _)
  have hinv_le : (1 : ℝ) / (m : ℝ) ≤ ε := by
    rw [div_le_iff₀ hm_pos]
    have h1 := (div_le_iff₀ hε).mp hm_ge
    linarith
  obtain ⟨N, hN⟩ := h d hd4 m hdm
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hnN : N ≤ n := le_trans (le_max_left N 1) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  have hnge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hpowR : (n : ℝ) ^ (2 * m - d) ≤ ((minimalDistinctDistances (ℝ^d) n : ℝ)) ^ (m * d) := by
    exact_mod_cast hN n hnN
  have hden_pos : (0 : ℝ) < ((m * d : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 0 < m * d)
  have hroot := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg n) _) hpowR
    (by positivity : (0 : ℝ) ≤ 1 / ((m * d : ℕ) : ℝ))
  have hlhs : ((n : ℝ) ^ (2 * m - d)) ^ ((1 : ℝ) / ((m * d : ℕ) : ℝ)) =
      (n : ℝ) ^ ((2 : ℝ) / (d : ℝ) - 1 / (m : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    congr 1
    have hle2 : d ≤ 2 * m := by omega
    rw [Nat.cast_sub hle2]
    push_cast
    field_simp [hm_pos.ne', hd_pos.ne']
  have hrhs : (((minimalDistinctDistances (ℝ^d) n : ℝ)) ^ (m * d)) ^ ((1 : ℝ) / ((m * d : ℕ) : ℝ)) =
      (minimalDistinctDistances (ℝ^d) n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hden_pos.ne', Real.rpow_one]
  rw [hlhs, hrhs] at hroot
  exact le_trans (Real.rpow_le_rpow_of_exponent_le hnge1 (by linarith)) hroot
