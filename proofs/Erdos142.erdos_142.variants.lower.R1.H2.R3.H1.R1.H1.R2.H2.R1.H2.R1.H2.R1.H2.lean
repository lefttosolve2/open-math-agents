import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1

-- Specialise the bound to N = b ^ m and rewrite log (b ^ m) ^ ε = m ^ ε * (log b) ^ ε.
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1.H2
  intro k b C c ε hb hε h m hm
  have hbm : 2 ≤ b ^ m := by
    calc 2 ≤ b := hb
      _ = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ m := Nat.pow_le_pow_right (by omega) hm
  have key := h (b ^ m) hbm
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
  have hlogb : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg hb1
  have hlog : Real.log (((b ^ m : ℕ)) : ℝ) = (m : ℝ) * Real.log (b : ℝ) := by
    push_cast
    rw [Real.log_pow]
  have hpow : Real.log (((b ^ m : ℕ)) : ℝ) ^ ε = (m : ℝ) ^ ε * Real.log (b : ℝ) ^ ε := by
    rw [hlog, Real.mul_rpow (Nat.cast_nonneg m) hlogb]
  have e : -c * Real.log (((b ^ m : ℕ)) : ℝ) ^ ε = -(c * Real.log (b : ℝ) ^ ε) * (m : ℝ) ^ ε := by
    rw [hpow]; ring
  rw [e] at key
  exact key
