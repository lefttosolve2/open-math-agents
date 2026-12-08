import OMAStatements.S_oeis_a162175

-- OEIS A162175: pointwise prime-gap bound for primes classified by weight.
-- Source: https://oeis.org/A162175

theorem OMA.solution : type_of% @OMA.S_oeis_a162175.main := by
  intro n hn
  obtain ⟨_, w, hGap, hDvd, _, hLevel⟩ := hn
  have hSquare : w ^ 2 ≤ OMA.S_oeis_a162175.reducedPrime n := calc
    w ^ 2 = w * w := pow_two w
    _ ≤ OMA.S_oeis_a162175.reducedPrime n / w * w := Nat.mul_le_mul_right w hLevel
    _ = OMA.S_oeis_a162175.reducedPrime n := Nat.div_mul_cancel hDvd
  have hWeight : (w : ℝ) ≤ Real.sqrt (OMA.S_oeis_a162175.reducedPrime n : ℝ) := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity)]
    exact_mod_cast hSquare
  have hGapReal : (OMA.S_oeis_a162175.primeGap n : ℝ) + 1 ≤ (w : ℝ) := by
    exact_mod_cast (show OMA.S_oeis_a162175.primeGap n + 1 ≤ w from hGap)
  linarith
