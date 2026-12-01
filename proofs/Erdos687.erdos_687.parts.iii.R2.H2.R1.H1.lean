import OMAReductions.R_Erdos687_erdos_687_parts_iii_R2_H2_R1

-- Step Erdos687.erdos_687.parts.iii.R2.H2.R1.H1: hypothesis H1 of reduction Erdos687.erdos_687.parts.iii.R2.H2.R1

theorem OMA.solution : OMA.R_Erdos687_erdos_687_parts_iii_R2_H2_R1.H1 := by
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  refine ⟨m + 1, Nat.succ_pos m, ?_⟩
  intro x B hB
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · have hkpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hinv : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ ε := by
      have hm1 : 1 / ε < ((m + 1 : ℕ) : ℝ) := by
        push_cast
        linarith
      have h1 : 1 < ((m + 1 : ℕ) : ℝ) * ε := (div_lt_iff₀ hε).mp hm1
      exact (div_le_iff₀ hkpos).mpr (by linarith)
    have hexp : (((m + 1) + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 1 + ε := by
      have hsplit : (((m + 1) + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) =
          1 + 1 / ((m + 1 : ℕ) : ℝ) := by
        push_cast
        have hne : (m : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hne]
      linarith
    have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    have hstep : (x : ℝ) ^ ((((m + 1) + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤ (B : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hx1 hexp).trans hB
    have hpow : ((x : ℝ) ^ ((((m + 1) + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ))) ^ (m + 1) ≤
        (B : ℝ) ^ (m + 1) :=
      pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg x) _) hstep (m + 1)
    have hlhs : ((x : ℝ) ^ ((((m + 1) + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ))) ^ (m + 1) =
        (x : ℝ) ^ ((m + 1) + 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg x)]
      rw [div_mul_cancel₀ _ hkpos.ne', Real.rpow_natCast]
    rw [hlhs] at hpow
    exact_mod_cast hpow
