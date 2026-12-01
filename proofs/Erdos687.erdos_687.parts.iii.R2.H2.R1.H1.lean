import OMAReductions.R_Erdos687_erdos_687_parts_iii_R2_H2_R1

/-!
# Erdos 687, step `R2.H2.R1.H1`: one integral power clears any real power margin.

Given `ε > 0`, pick `k` with `k ε ≥ 1`. If `x ^ (1 + ε) ≤ B` for naturals `x, B`, take
logarithms: `(1 + ε) log x ≤ log B` (the case `x = 0` is trivial). Then
`(k + 1) log x ≤ k (1 + ε) log x ≤ k log B`, because `log x ≤ k ε log x`. Exponentiating,
`x ^ (k + 1) ≤ B ^ k`. This is the uniform integral-exponent upgrade the parent step needs.
-/

theorem OMA.solution : OMA.R_Erdos687_erdos_687_parts_iii_R2_H2_R1.H1 := by
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hkpos : 0 < k := by
    have h1 : (0 : ℝ) < (k : ℝ) := lt_trans (by positivity : (0 : ℝ) < 1 / ε) hk
    exact_mod_cast h1
  have hkε : (1 : ℝ) ≤ (k : ℝ) * ε := by
    have hmul : (1 / ε) * ε < (k : ℝ) * ε := mul_lt_mul_of_pos_right hk hε
    have hone : (1 / ε) * ε = 1 := div_mul_cancel₀ 1 (ne_of_gt hε)
    linarith
  refine ⟨k, hkpos, fun x B hx => ?_⟩
  rcases Nat.eq_zero_or_pos x with h0 | hxp
  · subst h0
    simp
  · have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hxp
    have hxR : (0 : ℝ) < (x : ℝ) := by linarith
    have hBV : (0 : ℝ) < (B : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hxR _) hx
    have hlogx : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg hx1
    have hstep : (1 + ε) * Real.log (x : ℝ) ≤ Real.log (B : ℝ) := by
      have h := Real.log_le_log (Real.rpow_pos_of_pos hxR (1 + ε)) hx
      rwa [Real.log_rpow hxR] at h
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
    have hprod : (k : ℝ) * ((1 + ε) * Real.log (x : ℝ)) ≤ (k : ℝ) * Real.log (B : ℝ) :=
      mul_le_mul_of_nonneg_left hstep hk0
    have hlogle : Real.log (x : ℝ) ≤ (k : ℝ) * ε * Real.log (x : ℝ) := by
      nlinarith
    have hmain : ((k : ℝ) + 1) * Real.log (x : ℝ) ≤ (k : ℝ) * Real.log (B : ℝ) := by
      nlinarith
    have hpow : (x : ℝ) ^ (k + 1) ≤ (B : ℝ) ^ k := by
      rw [← Real.log_le_log_iff (pow_pos hxR _) (pow_pos hBV _)]
      rw [Real.log_pow, Real.log_pow]
      push_cast
      linarith
    exact_mod_cast hpow
