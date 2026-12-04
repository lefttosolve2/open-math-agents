import OMAReductions.R_Erdos323_erdos_323_parts_ii_R1_H2_R1

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos323_erdos_323_parts_ii_R1_H2_R1.H1 := by
  intro h k m hm hmk
  obtain ⟨C, X, _, hX⟩ := h k m hm hmk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  refine IsBigO.of_bound ((C : ℝ) ^ ((1 : ℝ) / (k : ℝ))) ?_
  filter_upwards [eventually_ge_atTop X] with x hx
  have hpowR : (x : ℝ) ^ m ≤ (C : ℝ) * ((Erdos323.f k m x : ℝ)) ^ k := by
    exact_mod_cast hX x hx
  have hroot := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg x) m) hpowR
    (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
  have hlhs : ((x : ℝ) ^ m) ^ ((1 : ℝ) / (k : ℝ)) = (x : ℝ) ^ ((m : ℝ) / (k : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg x)]
    congr 1
    ring
  have hrhs : ((C : ℝ) * ((Erdos323.f k m x : ℝ)) ^ k) ^ ((1 : ℝ) / (k : ℝ)) =
      (C : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * (Erdos323.f k m x : ℝ) := by
    rw [Real.mul_rpow (Nat.cast_nonneg C) (pow_nonneg (Nat.cast_nonneg _) k)]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    simp [hk_pos.ne']
  rw [hlhs, hrhs] at hroot
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg x) _),
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact hroot
