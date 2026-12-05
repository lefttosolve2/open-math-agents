import OMAReductions.R_Erdos695_erdos_695_variants_upperBound_R2

-- Step Erdos695.erdos_695.variants.upperBound.R2.H2: hypothesis H2 of reduction Erdos695.erdos_695.variants.upperBound.R2
-- Credit: @markgoho
-- H2 := ∀ (b q : ℕ → ℕ), q 0 = 2 → Monotone q →     (∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, (b j : ℝ) ≤ (j : ℝ) ^ (1 + ε)) →     (∀ j, q (2 ^ j) ≤ 2 ^ (2 ^ j * b j)) →     ∃ o : ℕ → ℝ, (o =o[atTop] (1 : ℕ → ℝ)) ∧       ∀ k, (q k : ℝ) ≤ exp ((k + 1) * log (k + 1) ^ (1 + o k))

theorem OMA.solution : OMA.R_Erdos695_erdos_695_variants_upperBound_R2.H2 := by
  exact OMA.R_Erdos695_erdos_695_variants_upperBound_R2.dyadicInterpolation
