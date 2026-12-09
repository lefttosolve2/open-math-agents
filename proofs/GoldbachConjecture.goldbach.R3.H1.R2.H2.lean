import OMAReductions.R_GoldbachConjecture_goldbach_R3_H1_R2

-- Step GoldbachConjecture.goldbach.R3.H1.R2.H2
-- Credit: @Varun2616

-- The singular series `S n` of the reduction is the literal `1.3203236316` (twice the twin prime
-- constant, written as a decimal) times a product over the odd primes dividing `n` of
-- `(p - 1) / (p - 2)`. Every factor of that product is at least `1`, so `1.32 ≤ S n` is
-- elementary: no estimate of the twin prime constant itself is involved.
theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R3_H1_R2.H2 := by
  intro n _ _
  have h : (1 : ℝ) ≤ ∏ p ∈ (Finset.range (n + 1)).filter
      (fun p => Nat.Prime p ∧ 2 < p ∧ p ∣ n), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    apply Finset.one_le_prod
    intro p hp
    have h3 : 3 ≤ p := (Finset.mem_filter.mp hp).2.2.1
    have h3' : (3 : ℝ) ≤ p := by exact_mod_cast h3
    rw [one_le_div (by linarith)]
    linarith
  have key : (1.32 : ℝ) ≤ (1.3203236316 : ℝ) * ∏ p ∈ (Finset.range (n + 1)).filter
      (fun p => Nat.Prime p ∧ 2 < p ∧ p ∣ n), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    calc (1.32 : ℝ) ≤ 1.3203236316 * 1 := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by norm_num)
  exact key
