import OMAReductions.R_Erdos661_erdos_661_variants_little_o_distinct_distances_R1_H2_R1

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos661_erdos_661_variants_little_o_distinct_distances_R1_H2_R1.H1 := by
  intro h
  obtain ⟨C, N₀, hC1, hN⟩ := h
  have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (by omega : 0 < C)
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨Real.sqrt (Real.log 2 / (C : ℝ)), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max N₀ 2)] with n hn
  have hnN : N₀ ≤ n := le_trans (le_max_left N₀ 2) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right N₀ 2) hn
  have hlogn_pos : (0 : ℝ) < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog_le : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    have h1 := Real.log_le_log (pow_pos (by norm_num) _) hpow
    rwa [Real.log_pow] at h1
  have hnatlog_le : (Nat.log 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 :=
    (le_div_iff₀ hlog2_pos).mpr hlog_le
  have hsqR : (n : ℝ) ^ 2 ≤ (C : ℝ) * (Nat.log 2 n : ℝ) *
      (minimalDistinctDistances (EuclideanSpace ℝ (Fin 2)) (2 * n) : ℝ) ^ 2 := by
    exact_mod_cast hN n hnN
  have hsq2 : (n : ℝ) ^ 2 ≤ (C : ℝ) * (Real.log (n : ℝ) / Real.log 2) *
      (minimalDistinctDistances (EuclideanSpace ℝ (Fin 2)) (2 * n) : ℝ) ^ 2 := by
    have hmul : (C : ℝ) * (Nat.log 2 n : ℝ) ≤ (C : ℝ) * (Real.log (n : ℝ) / Real.log 2) :=
      mul_le_mul_of_nonneg_left hnatlog_le hC_pos.le
    exact le_trans hsqR (mul_le_mul_of_nonneg_right hmul (sq_nonneg _))
  have hsq3 : (Real.sqrt (Real.log 2 / (C : ℝ)) * ((n : ℝ) / Real.sqrt (Real.log (n : ℝ)))) ^ 2 ≤
      (minimalDistinctDistances (EuclideanSpace ℝ (Fin 2)) (2 * n) : ℝ) ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hlogn_pos.le]
    have hden_pos : (0 : ℝ) < (C : ℝ) * Real.log (n : ℝ) := by positivity
    have hrew : Real.log 2 / (C : ℝ) * ((n : ℝ) ^ 2 / Real.log (n : ℝ)) =
        Real.log 2 * (n : ℝ) ^ 2 / ((C : ℝ) * Real.log (n : ℝ)) := by ring
    rw [hrew, div_le_iff₀ hden_pos]
    have hmul := mul_le_mul_of_nonneg_left hsq2 hlog2_pos.le
    have hrhs_eq : Real.log 2 * ((C : ℝ) * (Real.log (n : ℝ) / Real.log 2) *
        (minimalDistinctDistances (EuclideanSpace ℝ (Fin 2)) (2 * n) : ℝ) ^ 2) =
        (minimalDistinctDistances (EuclideanSpace ℝ (Fin 2)) (2 * n) : ℝ) ^ 2 * ((C : ℝ) * Real.log (n : ℝ)) := by
      field_simp [hlog2_pos.ne']
    linarith
  have hrt := Real.sqrt_le_sqrt hsq3
  rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (Nat.cast_nonneg _)] at hrt
  exact hrt
