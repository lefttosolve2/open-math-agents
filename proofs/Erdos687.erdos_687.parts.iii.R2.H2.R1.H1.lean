import OMAReductions.R_Erdos687_erdos_687_parts_iii_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos687_erdos_687_parts_iii_R2_H2_R1.H1 := by
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hkR : (0 : ℝ) < k := lt_trans (by positivity) hk
  have hkpos : 0 < k := by exact_mod_cast hkR
  refine ⟨k, hkpos, ?_⟩
  intro x B hxB
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · rw [pow_succ, mul_zero]
    exact Nat.zero_le _
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hk' : 1 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk
  have hinv : 1 / (k : ℝ) ≤ ε := by
    rw [div_le_iff₀ hkR]
    linarith
  have h1 : (x : ℝ) ^ (1 + 1 / (k : ℝ)) ≤ B :=
    le_trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)) hxB
  have h2 : ((x : ℝ) ^ (1 + 1 / (k : ℝ))) ^ k ≤ (B : ℝ) ^ k :=
    pow_le_pow_left₀ (by positivity) h1 k
  have he : (1 + 1 / (k : ℝ)) * (k : ℝ) = ((k + 1 : ℕ) : ℝ) := by
    rw [add_mul, one_div, inv_mul_cancel₀ hkR.ne', one_mul, Nat.cast_add, Nat.cast_one]
  have h3 : ((x : ℝ) ^ (1 + 1 / (k : ℝ))) ^ k = (x : ℝ) ^ (k + 1) := by
    rw [← Real.rpow_natCast ((x : ℝ) ^ (1 + 1 / (k : ℝ))) k, ← Real.rpow_mul (by positivity), he,
      Real.rpow_natCast]
  rw [h3] at h2
  exact_mod_cast h2
