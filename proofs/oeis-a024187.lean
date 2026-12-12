import OMAStatements.S_oeis_a024187

-- Adapted from the upstream generating polynomial proof
-- https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a024187.lean
-- Starting with X³ puts the Stirling index at its actual degree, so one
-- coefficient induction also handles all three vanishing low degrees.
open OMA.S_oeis_a024187 Polynomial Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a024187.main := by
  have h (m k : ℕ) : rStirling 3 m k =
      (X ^ 3 * ∏ i ∈ Icc 3 (m+2), (X + C i : ℕ[X])).coeff k := by
    induction m generalizing k with
    | zero => simp [rStirling, coeff_X_pow]
    | succ m ih =>
      rw [show m.succ + 2 = m+2+1 from rfl, prod_Icc_succ_top (show 3 ≤ m+2+1 by omega),
        ← mul_assoc, mul_add]
      cases k <;>
        simp only [rStirling, ih, coeff_add, coeff_mul_X_zero, coeff_mul_X, coeff_mul_C] <;> ring
  intro n _
  rw [A001711, h, show (4 : ℕ) = 1+3 from rfl, coeff_X_pow_mul]
  simpa [a, Nat.add_assoc] using
    (prod_X_add_C_coeff (Icc 3 (n+3)) (fun i => i) (k := 1) (by simp)).symm
