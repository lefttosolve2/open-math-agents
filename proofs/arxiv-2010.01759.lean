import OMAStatements.S_arxiv_2010_01759

open OMA.S_arxiv_2010_01759

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_01759.main := by
  intro n r s _ γ
  apply Finset.prod_congr rfl
  intro j _
  apply congrArg (integerCoeff (γ j))
  let u := loweringUnit (MvPolynomial (Fin n) ℤ)
  change u.val ^ r *
    ((u ^ (-((r + j.val : ℕ) : ℤ))).val * _) = (u ^ (-(j.val : ℤ))).val * _
  rw [← mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast,
    ← zpow_add]
  have hexp : (r : ℤ) + -((r + j.val : ℕ) : ℤ) = -(j.val : ℤ) := by
    push_cast
    ring
  rw [hexp]
