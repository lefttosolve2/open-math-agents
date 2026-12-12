import OMAReductions.R_oeis_a094960_R1

-- Use the bound from @muhuuh, with a direct test of the prime predicate.
theorem OMA.solution : OMA.R_oeis_a094960_R1.H1 := by
  have t : ∀ k < 501, 78 < k → ∃ p < 24, p.Prime ∧ 3 ≤ p ∧ p ≤ k % p + (k / p) % p := by
    decide +kernel
  intro k a b
  obtain ⟨p, _, h⟩ := t k (by omega) a
  exact ⟨p,h⟩
