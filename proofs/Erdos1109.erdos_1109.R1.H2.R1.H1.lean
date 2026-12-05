import OMAReductions.R_Erdos1109_erdos_1109_R1_H2_R1

/-! Credit: @acse-bq23. -/

open Filter Asymptotics Erdos1109

theorem OMA.solution : OMA.R_Erdos1109_erdos_1109_R1_H2_R1.H1 := by
  intro bound ε hε _
  obtain ⟨t, ht⟩ := exists_nat_gt (1 / ε)
  let m := t + 2
  have hm : 2 ≤ m := by dsimp [m]; omega
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have he : (m : ℝ)⁻¹ ≤ ε := by
    apply (inv_le_iff_one_le_mul₀' hmpos).2
    have h := (div_lt_iff₀ hε).1 ht
    dsimp [m]
    push_cast
    nlinarith
  obtain ⟨C, K, _, hbound⟩ := bound m hm
  refine IsBigO.of_bound ((C : ℝ) ^ (m : ℝ)⁻¹) ?_
  filter_upwards [eventually_ge_atTop (max K 1)] with N hN
  have h₁ : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hpow : (f N : ℝ) ^ m ≤ (C : ℝ) * N := by
    exact_mod_cast hbound N (by omega)
  change ‖(f N : ℝ)‖ ≤ _ * ‖(N : ℝ) ^ ε‖
  rw [Real.norm_of_nonneg (show 0 ≤ (f N : ℝ) by positivity),
    Real.norm_of_nonneg (show 0 ≤ (N : ℝ) ^ ε by positivity)]
  calc
    (f N : ℝ) = ((f N : ℝ) ^ m) ^ (m : ℝ)⁻¹ :=
      (Real.pow_rpow_inv_natCast (by positivity) (by omega)).symm
    _ ≤ ((C : ℝ) * N) ^ (m : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) hpow (by positivity)
    _ = (C : ℝ) ^ (m : ℝ)⁻¹ * (N : ℝ) ^ (m : ℝ)⁻¹ := Real.mul_rpow (by positivity) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h₁ he) (by positivity)
