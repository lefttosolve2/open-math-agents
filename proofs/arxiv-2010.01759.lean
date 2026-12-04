import OMAStatements.S_arxiv_2010_01759

namespace OMA.P_arxiv_2010_01759

open OMA.S_arxiv_2010_01759
open PowerSeries

private lemma factor_eq (n r j : ℕ) :
    (1 - X : PowerSeries (MvPolynomial (Fin n) ℤ)) ^ r * kSeries n (r + j) = kSeries n j := by
  unfold kSeries
  have h1 : (1 - X : PowerSeries (MvPolynomial (Fin n) ℤ)) ^ r =
      ((loweringUnit (MvPolynomial (Fin n) ℤ) ^ (r : ℤ)).val) := by
    rw [zpow_natCast, Units.val_pow_eq_pow_val]
    rfl
  rw [h1, ← mul_assoc, ← Units.val_mul, ← zpow_add]
  have h2 : (r : ℤ) + -(↑(r + j) : ℤ) = -(j : ℤ) := by push_cast; ring
  rw [h2]

theorem solution : type_of% @OMA.S_arxiv_2010_01759.main := by
  intro n r s _ γ
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [factor_eq]

end OMA.P_arxiv_2010_01759

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_01759.main :=
  OMA.P_arxiv_2010_01759.solution
