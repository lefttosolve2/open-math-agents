import OMAReductions.R_oeis_a308394_R1_H1_R2

-- Step oeis-a308394.R1.H1.R2.H2: hypothesis H2 of reduction oeis-a308394.R1.H1.R2
-- Credit: @Whiteoak789
-- H2 := ∀ q r s h c : ℕ, q.Prime → q % 8 = 3 → q = c^2 + 2 → 1 < h →     0 < r → 0 < s → 2^r = q*h+1 → q^s = 2*h+1 → False  /-! ### The square family is impossible -/

theorem OMA.solution : OMA.R_oeis_a308394_R1_H1_R2.H2 := by
  exact OMA.R_oeis_a308394_R1_H1_R2.square_case

