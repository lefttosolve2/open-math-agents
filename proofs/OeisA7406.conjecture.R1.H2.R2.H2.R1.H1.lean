import OMAReductions.R_OeisA7406_conjecture_R1_H2_R2_H2_R1

-- Step OeisA7406.conjecture.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction OeisA7406.conjecture.R1.H2.R2.H2.R1
-- Credit: @markgoho
-- H1 := ∀ p : ℕ, p.Prime → 5 < p → ∀ t r : ℕ, r < p →     let S (k n : ℕ) : ℚ := ∑ i ∈ range n, 1 / ((i:ℚ)+1)^k     let T := (t : ℚ)     let P := (p : ℚ)     let full := T*S 2 (p-1)     let tail := S 2 r - 2*(T*P)*S 3 r + 3*(T*P)^2*S 4 r     ∃ e : ℚ, ¬ p ∣ e.den ∧ S 2 (t*p+r) = S 2 t/P^2 + full + tail + P^3*e

theorem OMA.solution : OMA.R_OeisA7406_conjecture_R1_H2_R2_H2_R1.H1 := by
  exact OMA.R_OeisA7406_conjecture_R1_H2_R2_H2_R1.block_expansion
