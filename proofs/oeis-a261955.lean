import OMAStatements.S_oeis_a261955

open OMA.S_oeis_a261955 PowerSeries

private lemma R (m : ℕ) : a (m + 14) = a (m + 12) + a (m + 6) - a (m + 4) := by
  have : a (m + 14) = a (m + 12) + inc (m + 14) := rfl
  have : a (m + 6) = a (m + 4) + inc (m + 6) := rfl
  simp only [inc, show (m + 14) % 8 = (m + 6) % 8 by omega] at *; omega

theorem OMA.solution : type_of% @OMA.S_oeis_a261955.main := by
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 14 := ⟨n - 14, by omega⟩
    simpa using R m
  rw [show ((X - 1) ^ 2 * (X + 1) ^ 2 * (X ^ 2 + 1) * (X ^ 4 + 1) : ℤ⟦X⟧) = X ^ 10 - X ^ 8 - X ^ 2 + 1 by ring]
  simp only [← map_ofNat (C (R := ℤ))]
  ext n
  simp only [mul_sub, mul_add, mul_one, map_add, map_sub, map_neg, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_X, coeff_one, coeff_mk]
  by_cases hn : 14 ≤ n
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 14 := ⟨n - 14, by omega⟩
    simp; linarith [R m]
  · interval_cases n <;> simp [a, inc]
