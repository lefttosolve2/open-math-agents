import OMAReductions.R_Erdos773_erdos_773_R1_H2_R1

open Filter
open scoped Classical

theorem OMA.solution : OMA.R_Erdos773_erdos_773_R1_H2_R1.H1 := by
  intro h ε hε
  set m : ℕ := max 2 (Nat.ceil (1 / ε))
  have hm2 : 2 ≤ m := le_max_left _ _
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have h_inv_le : 1 / (m : ℝ) ≤ ε := by
    have hceil : 1 / ε ≤ (m : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 2 _)
    rw [div_le_iff₀ hm_pos]
    have h1 := (div_le_iff₀ hε).mp hceil
    linarith
  obtain ⟨K, hK⟩ := h m hm2
  refine eventually_atTop.mpr ⟨K, fun k hk => ?_⟩
  obtain ⟨A, hsub, hpow, hsidon⟩ := hK k hk
  refine ⟨A, hsub, ?_, hsidon⟩
  have hbase_ge_one : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_pow k 2 (by norm_num)
  have hexp_le : 1 - ε ≤ ((m - 1 : ℕ) : ℝ) / (m : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    have hdiv : ((m : ℝ) - 1) / (m : ℝ) = 1 - 1 / (m : ℝ) := by field_simp
    linarith
  have hmono : ((2 ^ k : ℕ) : ℝ) ^ (1 - ε) ≤ ((2 ^ k : ℕ) : ℝ) ^ (((m - 1 : ℕ) : ℝ) / (m : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hbase_ge_one hexp_le
  have hpow_r : (((2 ^ k : ℕ) : ℝ) ^ (((m - 1 : ℕ) : ℝ) / (m : ℝ))) ^ m ≤ (A.card : ℝ) ^ m := by
    rw [← Real.rpow_natCast (((2 ^ k : ℕ) : ℝ) ^ _) m, ← Real.rpow_mul (Nat.cast_nonneg _)]
    have hmul : (((m - 1 : ℕ) : ℝ) / (m : ℝ)) * (m : ℝ) = ((m - 1 : ℕ) : ℝ) := by
      field_simp
    rw [hmul, Real.rpow_natCast]
    have hnat : (((2 ^ k) ^ (m - 1) : ℕ) : ℝ) ≤ ((A.card ^ m : ℕ) : ℝ) := by
      exact_mod_cast hpow
    simpa using hnat
  exact le_trans hmono (le_of_pow_le_pow_left₀ (by omega) (Nat.cast_nonneg _) hpow_r)
