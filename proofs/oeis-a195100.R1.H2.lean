import OMAReductions.R_oeis_a195100_R1

-- Step oeis-a195100.R1.H2: hypothesis H2 of reduction oeis-a195100.R1
-- Credit: @Asynonymous
-- H2 := ∀ C : ℝ, 0 < C →   (∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x + C * (Real.log x)^2) →   {n : ℕ | ¬ ∃ p : ℕ, p.Prime ∧ ((n : ℝ) - 1) * Real.sqrt ((n : ℝ) - 1) < (p : ℝ) ∧       (p : ℝ) ≤ (n : ℝ) * Real.sqrt (n : ℝ)}.Finite

theorem OMA.solution : OMA.R_oeis_a195100_R1.H2 :=
  OMA.R_oeis_a195100_R1.bridge

