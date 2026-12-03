import OMAStatements.S_arxiv_2010_01759
import Mathlib

/-!
The series at level `b` is the `(-b)`-th power of the unit `1 - X` times the complete homogeneous
series, so multiplying the level `r + j` series by `(1 - X) ^ r` gives the level `j` series.
The two products then agree factor by factor.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_01759.main := by
  intro n r s _ γ
  refine Finset.prod_congr rfl fun j _ => ?_
  congr 1
  unfold OMA.S_arxiv_2010_01759.kSeries
  have h : ((1 : PowerSeries (MvPolynomial (Fin n) ℤ)) - PowerSeries.X) ^ r =
      ((OMA.S_arxiv_2010_01759.loweringUnit (MvPolynomial (Fin n) ℤ)) ^ (r : ℤ)).val := by
    rw [zpow_natCast, Units.val_pow_eq_pow_val]
    rfl
  have e : (r : ℤ) + -((r + j.val : ℕ) : ℤ) = -((j.val : ℕ) : ℤ) := by
    push_cast
    ring
  rw [h, ← mul_assoc, ← Units.val_mul, ← zpow_add, e]
