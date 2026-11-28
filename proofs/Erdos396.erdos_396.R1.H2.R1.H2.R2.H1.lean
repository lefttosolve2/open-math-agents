import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H2.R2
-- Credit: @dinamicoplus
-- H1 := by   classical   exact ∀ C : ℕ, ∃ L : ℕ, ∀ N ≥ L,     C * ((Finset.range N).filter (fun m => ∃ p : ℕ, p.Prime ∧ p ≤ 17 ∧       (m + 9).centralBinom.factorization p <         (m.descFactorial 9).factorization p +         ((m + 9).descFactorial 9).factorization p)).card ≤ N

-- The merged reduction module already contains a complete proof of this hypothesis
-- (small_prime_density, by kaleidoKurt); the step is closed by citing it.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2.H1 :=
  OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2.small_prime_density

