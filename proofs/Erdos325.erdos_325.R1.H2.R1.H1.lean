import OMAReductions.R_Erdos325_erdos_325_R1_H2_R1

/-!
# Erdos325 step `R1.H2.R1.H1`: an integer moment bound gives a real power saving.

If `f B ^ m <= A * B ^ (3 m - 1)` for all `B`, taking `m`-th roots gives
`f B <= A ^ (1/m) * B ^ (3 - 1/m)`, so the exponent saving `δ = 1/m` is positive and the
constant `A ^ (1/m)` is independent of `B`.
-/

open Filter

theorem OMA.solution : OMA.R_Erdos325_erdos_325_R1_H2_R1.H1 := by
  rintro f ⟨m, A, hm, hbound⟩
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hA0 : (0 : ℝ) ≤ (A : ℝ) := by positivity
  refine ⟨(1 : ℝ) / (m : ℝ), by positivity, (A : ℝ) ^ (((m : ℕ) : ℝ)⁻¹), ?_⟩
  intro B
  have hbase : (0 : ℝ) ≤ (B : ℝ) := by positivity
  rcases Nat.eq_zero_or_pos B with hB | hB
  · subst hB
    have hf0 : f 0 = 0 := by
      have h := hbound 0
      have hz : (0 : ℕ) ^ (3 * m - 1) = 0 := zero_pow (by omega)
      rw [hz, mul_zero] at h
      by_contra hne
      have hpos : 0 < f 0 := Nat.pos_of_ne_zero hne
      have hpos' : 0 < f 0 ^ m := pow_pos hpos m
      omega
    have hd : (3 : ℝ) - 1 / (m : ℝ) ≠ 0 := by
      have hle : (1 : ℝ) / (m : ℝ) ≤ 1 := by
        rw [div_le_one hmR]
        exact_mod_cast hm
      intro hcontra
      linarith
    rw [hf0]
    push_cast
    rw [Real.zero_rpow hd]
    norm_num
  · have hcast : ((f B : ℝ)) ^ m ≤ (A : ℝ) * (B : ℝ) ^ (3 * m - 1) := by
      have h := hbound B
      have h2 : ((f B) ^ m : ℝ) ≤ ((A * B ^ (3 * m - 1) : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at h2
      exact h2
    have hcube : ((f B : ℝ)) ^ m
        ≤ ((A : ℝ) ^ (((m : ℕ) : ℝ)⁻¹) * (B : ℝ) ^ (3 - 1 / (m : ℝ))) ^ m := by
      have hRHS : ((A : ℝ) ^ (((m : ℕ) : ℝ)⁻¹) * (B : ℝ) ^ (3 - 1 / (m : ℝ))) ^ m
          = (A : ℝ) * (B : ℝ) ^ (3 * m - 1) := by
        rw [mul_pow]
        have h1 : ((A : ℝ) ^ (((m : ℕ) : ℝ)⁻¹)) ^ m = (A : ℝ) := by
          have he : (((m : ℕ) : ℝ)⁻¹ * (m : ℝ)) = 1 := by
            rw [inv_mul_cancel₀ (ne_of_gt hmR)]
          calc ((A : ℝ) ^ (((m : ℕ) : ℝ)⁻¹)) ^ m
              = (A : ℝ) ^ (((m : ℕ) : ℝ)⁻¹ * (m : ℝ)) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hA0]
            _ = (A : ℝ) := by rw [he, Real.rpow_one]
        have h2 : ((B : ℝ) ^ (3 - 1 / (m : ℝ))) ^ m = (B : ℝ) ^ (3 * m - 1) := by
          have he : (3 - 1 / (m : ℝ)) * (m : ℝ) = ((3 * m - 1 : ℕ) : ℝ) := by
            have hsub : ((3 * m - 1 : ℕ) : ℝ) = 3 * (m : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ 3 * m)]
              push_cast
              ring
            rw [hsub]
            field_simp
          calc ((B : ℝ) ^ (3 - 1 / (m : ℝ))) ^ m
              = (B : ℝ) ^ ((3 - 1 / (m : ℝ)) * (m : ℝ)) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hbase]
            _ = (B : ℝ) ^ ((3 * m - 1 : ℕ) : ℝ) := by rw [he]
            _ = (B : ℝ) ^ (3 * m - 1) := by rw [Real.rpow_natCast]
        rw [h1, h2]
      rw [hRHS]
      exact hcast
    exact le_of_pow_le_pow_left₀ (by omega : m ≠ 0) (by positivity) hcube


