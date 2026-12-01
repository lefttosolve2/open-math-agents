import OMAReductions.R_oeis_a144104_R1

open OMA.S_oeis_a144104

theorem OMA.solution : OMA.R_oeis_a144104_R1.H1 := by
  intro h n hn
  obtain ⟨h1, h2⟩ := h n hn
  refine ⟨?_, h2⟩
  have hA : (0 : ℝ) < (prime (n + 1) : ℝ) := by
    have hp : 0 < prime (n + 1) := by
      unfold prime
      exact (Nat.prime_nth_prime _).pos
    exact_mod_cast hp
  have hB : (0 : ℝ) < (prime n : ℝ) := by
    have hp : 0 < prime n := by
      unfold prime
      exact (Nat.prime_nth_prime _).pos
    exact_mod_cast hp
  have h1' : ((prime (n + 1) : ℕ) : ℝ) ^ n < ((prime n : ℕ) : ℝ) ^ (n + 1) := by
    exact_mod_cast h1
  have hn0 : n ≠ 0 := by omega
  have ex : (1 : ℝ) / ((n : ℝ) + 1) = (((n + 1 : ℕ) : ℝ))⁻¹ := by
    rw [one_div]
    norm_cast
  have ey : (1 : ℝ) / (n : ℝ) = ((n : ℝ))⁻¹ := one_div _
  rw [ex, ey]
  have hx : (((prime (n + 1) : ℝ)) ^ ((((n + 1 : ℕ) : ℝ))⁻¹)) ^ (n + 1) = (prime (n + 1) : ℝ) :=
    Real.rpow_inv_natCast_pow hA.le (Nat.succ_ne_zero n)
  have hy : (((prime n : ℝ)) ^ (((n : ℝ))⁻¹)) ^ n = (prime n : ℝ) :=
    Real.rpow_inv_natCast_pow hB.le hn0
  by_contra hlt
  push_neg at hlt
  have key := pow_le_pow_left₀ (Real.rpow_nonneg hB.le _) hlt (n * (n + 1))
  have e1 : (((prime n : ℝ)) ^ (((n : ℝ))⁻¹)) ^ (n * (n + 1)) = (prime n : ℝ) ^ (n + 1) := by
    rw [pow_mul, hy]
  have e2 : (((prime (n + 1) : ℝ)) ^ ((((n + 1 : ℕ) : ℝ))⁻¹)) ^ (n * (n + 1))
      = (prime (n + 1) : ℝ) ^ n := by
    rw [mul_comm n (n + 1), pow_mul, hx]
  rw [e1, e2] at key
  linarith
