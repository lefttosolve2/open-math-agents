import OMAReductions.R_Erdos1087_erdos_1087_R1_H2_R1

open Filter Asymptotics Erdos1087

theorem OMA.solution : OMA.R_Erdos1087_erdos_1087_R1_H2_R1.H1 := by
  intro h ε hε _
  set m := max 3 (Nat.ceil (1 / ε))
  have hm3 : 3 ≤ m := le_max_left 3 _
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_ge : 1 / ε ≤ (m : ℝ) := le_trans (Nat.le_ceil (1 / ε)) (by exact_mod_cast le_max_right 3 _)
  have hinv_le : (1 : ℝ) / (m : ℝ) ≤ ε := by
    rw [div_le_iff₀ hm_pos]
    have h1 := (div_le_iff₀ hε).mp hm_ge
    linarith
  obtain ⟨C, N, _, hN⟩ := h m hm3
  refine IsBigO.of_bound ((C : ℝ) ^ ((1 : ℝ) / (m : ℝ))) ?_
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hnN : N ≤ n := le_trans (le_max_left N 1) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hpowR : ((f n : ℝ)) ^ m ≤ (C : ℝ) * (n : ℝ) ^ (3 * m + 1) := by
    exact_mod_cast hN n hnN
  have hroot := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg _) m) hpowR (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
  have hlhs : (((f n : ℝ)) ^ m) ^ ((1 : ℝ) / (m : ℝ)) = (f n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    simp [hm_ne]
  have hrhs : ((C : ℝ) * (n : ℝ) ^ (3 * m + 1)) ^ ((1 : ℝ) / (m : ℝ)) =
      (C : ℝ) ^ ((1 : ℝ) / (m : ℝ)) * (n : ℝ) ^ (3 + (1 : ℝ) / (m : ℝ)) := by
    rw [Real.mul_rpow (Nat.cast_nonneg C) (pow_nonneg hn_nonneg _)]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_nonneg]
    congr 1
    push_cast
    field_simp [hm_pos.ne']
  rw [hlhs, hrhs] at hroot
  have hmono : (n : ℝ) ^ (3 + (1 : ℝ) / (m : ℝ)) ≤ (n : ℝ) ^ (3 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg hn_nonneg _)]
  exact le_trans hroot (mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg (Nat.cast_nonneg C) _))
