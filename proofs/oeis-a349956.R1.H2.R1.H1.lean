import OMAReductions.R_oeis_a349956_R1_H2_R1

-- Step oeis-a349956.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a349956.R1.H2.R1
-- Credit: @reiavalon
-- H1 := ∀ m : ℕ, (m = 5 ∨ m = 65 ∨ m = 85) → ∀ n : ℕ, 150 < n → n ≤ 250 →     ∃ x y z w : ℕ, m * n = m * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4

theorem OMA.solution : OMA.R_oeis_a349956_R1_H2_R1.H1 :=
  OMA.R_oeis_a349956_R1_H2_R1.H1_holds

