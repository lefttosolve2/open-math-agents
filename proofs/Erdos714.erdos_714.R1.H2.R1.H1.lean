import OMAReductions.R_Erdos714_erdos_714_R1_H2_R1

open Filter SimpleGraph

theorem OMA.solution : OMA.R_Erdos714_erdos_714_R1_H2_R1.H1 := by
  intro h r hr
  obtain ⟨C, N, hC1, hN⟩ := h r hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (by omega : 0 < C)
  have hCr_pos : (0 : ℝ) < (C : ℝ) ^ ((1 : ℝ) / (r : ℝ)) := Real.rpow_pos_of_pos hC_pos _
  refine ⟨1 / (C : ℝ) ^ ((1 : ℝ) / (r : ℝ)), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  have hpowR : (n : ℝ) ^ (2 * r - 1) ≤
      (C : ℝ) * ((extremalNumber n (completeBipartiteGraph (Fin r) (Fin r)) : ℝ)) ^ r := by
    exact_mod_cast hN n hn
  have hroot := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg n) _) hpowR
    (by positivity : (0 : ℝ) ≤ 1 / (r : ℝ))
  have hlhs : ((n : ℝ) ^ (2 * r - 1)) ^ ((1 : ℝ) / (r : ℝ)) = (n : ℝ) ^ ((2 : ℝ) - 1 / (r : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    congr 1
    have hle : 1 ≤ 2 * r := by omega
    rw [Nat.cast_sub hle]
    push_cast
    field_simp [hr_pos.ne']
  have hrhs : ((C : ℝ) * ((extremalNumber n (completeBipartiteGraph (Fin r) (Fin r)) : ℝ)) ^ r) ^ ((1 : ℝ) / (r : ℝ)) =
      (C : ℝ) ^ ((1 : ℝ) / (r : ℝ)) * (extremalNumber n (completeBipartiteGraph (Fin r) (Fin r)) : ℝ) := by
    rw [Real.mul_rpow hC_pos.le (pow_nonneg (Nat.cast_nonneg _) r)]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hr_pos.ne', Real.rpow_one]
  rw [hlhs, hrhs] at hroot
  rw [one_div_mul_eq_div, div_le_iff₀ hCr_pos]
  linarith
