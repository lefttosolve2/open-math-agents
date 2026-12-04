import OMAReductions.R_Erdos789_erdos_789_variants_sq_R1_H2_R1

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos789_erdos_789_variants_sq_R1_H2_R1.H1 := by
  intro h
  obtain ⟨C, N, _, hN⟩ := h
  refine IsBigO.of_bound (Real.sqrt (C : ℝ)) ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have hle : (n : ℝ) ≤ (C : ℝ) * ((Erdos789.subsetSumThreshold n : ℝ)) ^ 2 := by
    exact_mod_cast hN n hn
  have hsq : Real.sqrt (n : ℝ) ≤ Real.sqrt ((C : ℝ) * ((Erdos789.subsetSumThreshold n : ℝ)) ^ 2) :=
    Real.sqrt_le_sqrt hle
  rw [Real.sqrt_mul (Nat.cast_nonneg C), Real.sqrt_sq (Nat.cast_nonneg _)] at hsq
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact hsq
