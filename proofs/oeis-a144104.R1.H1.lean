import OMAReductions.R_oeis_a144104_R1

theorem OMA.solution : OMA.R_oeis_a144104_R1.H1 := by
  intro h n hn
  obtain ⟨hint, hlog⟩ := h n hn
  refine ⟨?_, hlog⟩
  -- both primes are at least 2, hence positive in `ℝ`
  have hA2 : (2 : ℕ) ≤ OMA.S_oeis_a144104.prime (n + 1) := by
    have hp := (Nat.prime_nth_prime n).two_le
    simpa [OMA.S_oeis_a144104.prime] using hp
  have hB2 : (2 : ℕ) ≤ OMA.S_oeis_a144104.prime n := by
    have hp := (Nat.prime_nth_prime (n - 1)).two_le
    simpa [OMA.S_oeis_a144104.prime] using hp
  have hApos : (0 : ℝ) < (OMA.S_oeis_a144104.prime (n + 1) : ℝ) := by
    have : (2 : ℝ) ≤ (OMA.S_oeis_a144104.prime (n + 1) : ℝ) := by exact_mod_cast hA2
    linarith
  have hBpos : (0 : ℝ) < (OMA.S_oeis_a144104.prime n : ℝ) := by
    have : (2 : ℝ) ≤ (OMA.S_oeis_a144104.prime n : ℝ) := by exact_mod_cast hB2
    linarith
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  -- the integer comparison, as a comparison of positive reals
  have hcast : (OMA.S_oeis_a144104.prime (n + 1) : ℝ) ^ n <
      (OMA.S_oeis_a144104.prime n : ℝ) ^ (n + 1) := by
    exact_mod_cast hint
  -- the common exponent `c = 1/(n(n+1))`, positive
  set c : ℝ := 1 / ((n : ℝ) * ((n : ℝ) + 1)) with hcdef
  have hc : 0 < c := by
    rw [hcdef]
    positivity
  have hmul1 : (n : ℝ) * c = 1 / ((n : ℝ) + 1) := by
    rw [hcdef]
    field_simp
  have hmul2 : ((n : ℝ) + 1) * c = 1 / (n : ℝ) := by
    rw [hcdef]
    field_simp
  -- raising the integer comparison to the power `c`
  have key : ((OMA.S_oeis_a144104.prime (n + 1) : ℝ) ^ n) ^ c <
      ((OMA.S_oeis_a144104.prime n : ℝ) ^ (n + 1)) ^ c :=
    Real.rpow_lt_rpow (le_of_lt (pow_pos hApos n)) hcast hc
  have e1 : ((OMA.S_oeis_a144104.prime (n + 1) : ℝ) ^ n) ^ c =
      (OMA.S_oeis_a144104.prime (n + 1) : ℝ) ^ (1 / ((n : ℝ) + 1)) := by
    rw [← Real.rpow_natCast (OMA.S_oeis_a144104.prime (n + 1) : ℝ) n,
      ← Real.rpow_mul hApos.le, hmul1]
  have e2 : ((OMA.S_oeis_a144104.prime n : ℝ) ^ (n + 1)) ^ c =
      (OMA.S_oeis_a144104.prime n : ℝ) ^ (1 / (n : ℝ)) := by
    rw [← Real.rpow_natCast (OMA.S_oeis_a144104.prime n : ℝ) (n + 1)]
    push_cast
    rw [← Real.rpow_mul hBpos.le, hmul2]
  calc (OMA.S_oeis_a144104.prime (n + 1) : ℝ) ^ (1 / ((n : ℝ) + 1))
      = ((OMA.S_oeis_a144104.prime (n + 1) : ℝ) ^ n) ^ c := e1.symm
    _ < ((OMA.S_oeis_a144104.prime n : ℝ) ^ (n + 1)) ^ c := key
    _ = (OMA.S_oeis_a144104.prime n : ℝ) ^ (1 / (n : ℝ)) := e2
