import OMAStatements.S_arxiv_2010_01759
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `arxiv-2010.01759`: Removing leading zeroes by Katalan lowering operators

Let `u = loweringUnit (MvPolynomial (Fin n) ℤ)` be the power-series unit `1 - X`. By the
group-of-units exponent law `u ^ (r : ℤ) * u ^ (-(r + b : ℤ)) = u ^ (-(b : ℤ))`, multiplying
`kSeries n (r + b)` by `(1 - X) ^ r` cancels the factor `(1 - X) ^ (-r)` and equals `kSeries n b`.
Consequently, every factor in the product over `j : Fin s` agrees termwise.
-/

namespace OMA.S_arxiv_2010_01759.ProofAux

private lemma mul_kSeries (n r b : ℕ) :
    (1 - PowerSeries.X) ^ r * kSeries n (r + b) = kSeries n b := by
  unfold kSeries
  set u := loweringUnit (MvPolynomial (Fin n) ℤ)
  have hu : (1 - PowerSeries.X : PowerSeries (MvPolynomial (Fin n) ℤ)) ^ r =
      (u ^ (r : ℤ)).val := by
    rw [zpow_natCast, Units.val_pow_eq_pow_val]
    rfl
  rw [hu, ← mul_assoc, ← Units.val_mul, ← zpow_add]
  have hexp : (r : ℤ) + -((r + b : ℕ) : ℤ) = -(b : ℤ) := by
    push_cast
    ring
  rw [hexp]

private lemma main_proof : ∀ (n r s : ℕ), 0 < s → ∀ (γ : Fin s → ℤ),
    (∏ j : Fin s, integerCoeff (γ j) ((1 - PowerSeries.X) ^ r * kSeries n (r + j.val))) =
    ∏ j : Fin s, integerCoeff (γ j) (kSeries n j.val) := by
  intro n r s _ γ
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [mul_kSeries]

end OMA.S_arxiv_2010_01759.ProofAux

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_01759.main :=
  OMA.S_arxiv_2010_01759.ProofAux.main_proof
