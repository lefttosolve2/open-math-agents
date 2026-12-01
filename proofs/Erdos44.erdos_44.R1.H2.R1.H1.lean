import OMAReductions.R_Erdos44_erdos_44_R1_H2_R1

/-!
# Erdos 44, step `R1.H2.R1.H1`: squared Sidon bounds give arbitrary real loss.

A family of sets with `(m - 1)^2 M <= (m |S|)^2` for every `m >= 1` yields, for any `delta > 0`,
sets with `(1 - delta) sqrt M <= |S|`: take `m` with `m delta >= 1`, so `1 - delta <= (m - 1)/m`,
and take square roots of the bound for that `m`. The case `delta >= 1` is trivial.
-/

theorem OMA.solution : OMA.R_Erdos44_erdos_44_R1_H2_R1.H1 := by
  intro P hP δ hδ L
  by_cases hδ1 : 1 ≤ δ
  · obtain ⟨M, hM, S, hPS, -⟩ := hP 1 le_rfl L
    refine ⟨M, hM, S, hPS, ?_⟩
    have h1 : (1 - δ) ≤ 0 := by linarith
    have h2 : (0 : ℝ) ≤ Real.sqrt (M : ℝ) := Real.sqrt_nonneg _
    have h3 : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  · push Not at hδ1
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
    have hdiv : (1 : ℝ) < 1 / δ := by
      rw [lt_div_iff₀ hδ]
      linarith
    have hm2 : 2 ≤ m := by
      have h1 : (1 : ℝ) < (m : ℝ) := lt_trans hdiv hm
      have h1' : 1 < m := by exact_mod_cast h1
      omega
    have hm1 : 1 ≤ m := by omega
    have hδm : (1 : ℝ) ≤ (m : ℝ) * δ := by
      have hmul : (1 / δ) * δ < (m : ℝ) * δ := mul_lt_mul_of_pos_right hm hδ
      have hone : (1 / δ) * δ = 1 := div_mul_cancel₀ 1 (ne_of_gt hδ)
      linarith
    obtain ⟨M, hM, S, hPS, hineq⟩ := hP m hm1 L
    refine ⟨M, hM, S, hPS, ?_⟩
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hm1R : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
      have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub hm1]
        norm_num
      rw [hsub]
      linarith
    have hcast : (((m - 1 : ℕ) : ℝ)) ^ 2 * (M : ℝ) ≤ ((m : ℝ)) ^ 2 * (S.card : ℝ) ^ 2 := by
      have h : (((m - 1 : ℕ) : ℝ)) ^ 2 * (M : ℝ) ≤ ((m : ℝ) * (S.card : ℝ)) ^ 2 := by
        exact_mod_cast hineq
      rw [mul_pow] at h
      linarith
    have hsqle : Real.sqrt ((((m - 1 : ℕ) : ℝ)) ^ 2 * (M : ℝ)) ≤
        Real.sqrt (((m : ℝ)) ^ 2 * (S.card : ℝ) ^ 2) := Real.sqrt_le_sqrt hcast
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hm1R,
      Real.sqrt_sq hmR.le, Real.sqrt_sq (Nat.cast_nonneg S.card)] at hsqle
    have hfrac : (1 - δ) ≤ ((m - 1 : ℕ) : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ hmR]
      have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub hm1]
        norm_num
      rw [hsub]
      nlinarith
    have hstep : (1 - δ) * Real.sqrt (M : ℝ) ≤
        (((m - 1 : ℕ) : ℝ) / (m : ℝ)) * Real.sqrt (M : ℝ) :=
      mul_le_mul_of_nonneg_right hfrac (Real.sqrt_nonneg _)
    have hfin : (((m - 1 : ℕ) : ℝ) / (m : ℝ)) * Real.sqrt (M : ℝ) ≤ (S.card : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hmR]
      nlinarith [hsqle]
    linarith
