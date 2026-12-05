import OMAStatements.S_arxiv_2010_01759
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_01759.main := by
  intro n r s hs γ
  refine Finset.prod_congr rfl (fun j _ => ?_)
  congr 1
  unfold OMA.S_arxiv_2010_01759.kSeries
  rw [← mul_assoc]
  congr 1
  have h : (1 - PowerSeries.X : PowerSeries (MvPolynomial (Fin n) ℤ)) ^ r
      = ((OMA.S_arxiv_2010_01759.loweringUnit (MvPolynomial (Fin n) ℤ)) ^ (r : ℤ) :
          (PowerSeries (MvPolynomial (Fin n) ℤ))ˣ).val := by
    rw [zpow_natCast, Units.val_pow_eq_pow_val]
    rfl
  rw [h, ← Units.val_mul, ← zpow_add]
  congr 2
  push_cast
  ring
