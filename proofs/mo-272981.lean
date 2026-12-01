import OMAStatements.S_mo_272981

/-!
# mo-272981: the exponential of a product of diagonal matrices

`diag r · diag a = diag (r a)`, and `exp (diag v) = diag (exp ∘ v)` (`Matrix.exp_diagonal`).
Finally `exp (rᵢ aᵢ) = (exp aᵢ)^{rᵢ}`, since `(exp a)^r = exp (log (exp a) · r)`.
-/

-- Problem: MathOverflow 272981
-- Credit: @SulkBash

theorem OMA.solution : type_of% @OMA.S_mo_272981.main := by
  intro n r a
  rw [Matrix.diagonal_mul_diagonal, Matrix.exp_diagonal]
  congr 1
  funext i
  rw [Pi.coe_exp, ← Real.exp_eq_exp_ℝ, show (Real.exp (a i)).rpow (r i) = Real.exp (a i) ^ r i from rfl,
    Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  ring_nf
