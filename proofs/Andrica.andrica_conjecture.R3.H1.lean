import OMAReductions.R_Andrica_andrica_conjecture_R3

-- Credit: @ledester
-- Truncated subtraction gives the needed upper bound even for unordered inputs.
theorem OMA.solution : OMA.R_Andrica_andrica_conjecture_R3.H1 := by
  intro h n
  let p := n.nth Nat.Prime
  let q := (n+1).nth Nat.Prime
  let g := q - p - 1
  have bound : (q : ℝ) ≤ p + 1 + (g : ℝ) := by
    exact_mod_cast (show q ≤ p + 1 + g by omega)
  have gap : (g : ℝ)^2 < 4 * (p : ℝ) := by
    exact_mod_cast (show g^2 < 4*p from h n)
  change Real.sqrt q - Real.sqrt p < 1
  rw [sub_lt_iff_lt_add, Real.sqrt_lt' (by positivity)]
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg p), Real.sqrt_nonneg (p : ℝ)]
