import OMAReductions.R_oeis_a023887_R1_H2_R1_H2_R1_H1_R1

-- Step oeis-a023887.R1.H2.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a023887.R1.H2.R1.H2.R1.H1.R1
-- Credit: @Whiteoak789
-- H1 := ¬ (sigma ((5 : ℕ) ^ (5 - 1)) ((5 : ℕ) ^ (5 - 1))).Prime

/-- Aurifeuillian factorisation: with x = 5 t², 1 + x + x² + x³ + x⁴ =
(x² + 3x + 1)² − (5t(x + 1))². -/
theorem OMA.aurif_not_prime (t : ℕ) (ht : 2 ≤ t) :
    ¬ (1 + 5 * t ^ 2 + (5 * t ^ 2) ^ 2 + (5 * t ^ 2) ^ 3 + (5 * t ^ 2) ^ 4).Prime := by
  have hba : 5 * t * (5 * t ^ 2 + 1) + 2 ≤ (5 * t ^ 2) ^ 2 + 3 * (5 * t ^ 2) + 1 := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
    zify
    have hs : (0 : ℤ) ≤ s := by positivity
    nlinarith [sq_nonneg (s : ℤ), pow_nonneg hs 3, pow_nonneg hs 4]
  have e : 1 + 5 * t ^ 2 + (5 * t ^ 2) ^ 2 + (5 * t ^ 2) ^ 3 + (5 * t ^ 2) ^ 4 =
      ((5 * t ^ 2) ^ 2 + 3 * (5 * t ^ 2) + 1 - 5 * t * (5 * t ^ 2 + 1)) *
      ((5 * t ^ 2) ^ 2 + 3 * (5 * t ^ 2) + 1 + 5 * t * (5 * t ^ 2 + 1)) := by
    have hle : 5 * t * (5 * t ^ 2 + 1) ≤ (5 * t ^ 2) ^ 2 + 3 * (5 * t ^ 2) + 1 := by omega
    zify [hle]
    ring
  rw [e]
  apply Nat.not_prime_mul <;> omega

theorem OMA.solution : OMA.R_oeis_a023887_R1_H2_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a023887_R1_H2_R1_H2_R1_H1_R1.H1
  rw [show (5 : ℕ) ^ (5 - 1) = 5 ^ 4 by norm_num,
    ArithmeticFunction.sigma_apply_prime_pow (by norm_num : (5 : ℕ).Prime)]
  have hs : ∑ j ∈ Finset.range (4 + 1), (5 : ℕ) ^ (j * 5 ^ 4) =
      1 + 5 * (5 ^ 312) ^ 2 + (5 * (5 ^ 312) ^ 2) ^ 2 + (5 * (5 ^ 312) ^ 2) ^ 3 +
        (5 * (5 ^ 312) ^ 2) ^ 4 := by
    have hx : 5 * ((5 : ℕ) ^ 312) ^ 2 = 5 ^ (5 ^ 4) := by
      rw [← pow_mul, ← pow_succ']
      norm_num
    rw [hx]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, ← pow_mul]
    ring_nf
  rw [hs]
  exact OMA.aurif_not_prime _ (Nat.one_lt_pow (by norm_num) (by norm_num))
