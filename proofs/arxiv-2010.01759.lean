import OMAStatements.S_arxiv_2010_01759
import Mathlib

open PowerSeries

theorem OMA.key (n r j : ℕ) :
    (1 - X : PowerSeries (MvPolynomial (Fin n) ℤ)) ^ r * OMA.S_arxiv_2010_01759.kSeries n (r + j) =
      OMA.S_arxiv_2010_01759.kSeries n j := by
  unfold OMA.S_arxiv_2010_01759.kSeries
  set u := OMA.S_arxiv_2010_01759.loweringUnit (MvPolynomial (Fin n) ℤ)
  have hu : (u : PowerSeries (MvPolynomial (Fin n) ℤ)) = 1 - X := rfl
  rw [← hu, ← Units.val_pow_eq_pow_val, ← mul_assoc, ← Units.val_mul, ← zpow_natCast, ← zpow_add]
  congr 3
  push_cast
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_01759.main := by
  intro n r s _ γ
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [OMA.key]
