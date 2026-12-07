import OMAReductions.R_oeis_a094960_R1

theorem OMA.solution : OMA.R_oeis_a094960_R1.H1 := by
  have h : ∀ k, k ≤ 500 → 78 < k → ∃ p, p < 24 ∧ p.Prime ∧ 3 ≤ p ∧ p ≤ k % p + k / p % p := by decide +kernel
  exact fun k a b => (h k b a).imp fun _ h => h.2
