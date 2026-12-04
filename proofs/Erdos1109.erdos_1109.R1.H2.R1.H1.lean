import OMAReductions.R_Erdos1109_erdos_1109_R1_H2_R1

/-! Integer-power bounds imply the real-exponent asymptotic bound. -/

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos1109_erdos_1109_R1_H2_R1.H1 := by
  intro h ε hε _
  obtain ⟨m, hm⟩ := exists_nat_ge (max 2 (1 / ε))
  have hm₂ : 2 ≤ m := by
    exact_mod_cast (le_max_left (2 : ℝ) (1 / ε)).trans hm
  have hm₀ : m ≠ 0 := by omega
  have hmε : 1 ≤ ε * (m : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hε).mp ((le_max_right (2 : ℝ) (1 / ε)).trans hm)
  obtain ⟨C, N₀, hC, hbound⟩ := h m hm₂
  refine IsBigO.of_bound (C : ℝ) ?_
  filter_upwards [eventually_ge_atTop N₀, eventually_ge_atTop (1 : ℕ)] with N hN hN₁
  have hN_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN₁
  have hC_real : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
  have hC_nonneg : 0 ≤ (C : ℝ) := Nat.cast_nonneg C
  have hN_nonneg : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have hf_nonneg : 0 ≤ (Erdos1109.f N : ℝ) := Nat.cast_nonneg _
  have hpow_nonneg : 0 ≤ (N : ℝ) ^ ε := Real.rpow_nonneg hN_nonneg _
  have hNε : (N : ℝ) ≤ ((N : ℝ) ^ ε) ^ m := by
    simpa only [Real.rpow_one, Real.rpow_mul_natCast hN_nonneg ε m] using
      Real.rpow_le_rpow_of_exponent_le hN_real hmε
  change ‖(Erdos1109.f N : ℝ)‖ ≤ (C : ℝ) * ‖(N : ℝ) ^ ε‖
  rw [Real.norm_of_nonneg hf_nonneg, Real.norm_of_nonneg hpow_nonneg]
  apply (pow_le_pow_iff_left₀ hf_nonneg (mul_nonneg hC_nonneg hpow_nonneg) hm₀).mp
  calc
    (Erdos1109.f N : ℝ) ^ m ≤ (C : ℝ) * (N : ℝ) := by exact_mod_cast hbound N hN
    _ ≤ (C : ℝ) ^ m * ((N : ℝ) ^ ε) ^ m :=
      mul_le_mul (le_self_pow₀ hC_real hm₀) hNε hN_nonneg (pow_nonneg hC_nonneg m)
    _ = ((C : ℝ) * (N : ℝ) ^ ε) ^ m := (mul_pow _ _ _).symm
