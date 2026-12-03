import OMAStatements.S_arxiv_2010_01759

open OMA.S_arxiv_2010_01759 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_arxiv_2010_01759.main := by
  intro n r s _ γ
  refine Finset.prod_congr rfl (fun j _ => ?_)
  congr 1
  unfold kSeries
  set u := loweringUnit (MvPolynomial (Fin n) ℤ)
  have hu : (1 - X : PowerSeries (MvPolynomial (Fin n) ℤ)) = (u : PowerSeries _) := rfl
  rw [hu, ← mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast,
    ← zpow_add]
  congr 3
  push_cast
  ring
