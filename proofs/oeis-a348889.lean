import OMAStatements.S_oeis_a348889

theorem OMA.solution : type_of% @OMA.S_oeis_a348889.main := by
  have factors (k : ℕ) : (2*3^(k+1)).primeFactors = (2:ℕ).primeFactors ∪ (3:ℕ).primeFactors := by
    rw [Nat.primeFactors_mul (by decide) (by positivity), Nat.primeFactors_pow_succ]
  exact ⟨22, 2, 4, by decide, by decide, by decide, by decide, by decide,
    (factors 0).trans (factors 4).symm, (factors 1).trans (factors 4).symm⟩
