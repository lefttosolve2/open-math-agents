import OMAStatements.S_oeis_a282793

namespace OMA.R_oeis_a282793_R1

open Complex OMA.S_oeis_a282793

/-- At a zero on the critical line, the gamma factor and the derivative of the
completed zeta function determine the sign of the real part of ζ'. -/
def H1 : Prop := ∀ t ∈ positiveZeroHeights,
  (deriv riemannZeta (criticalPoint t)).re =
    (deriv completedRiemannZeta (criticalPoint t)).im * (Gammaℝ (criticalPoint t)).im /
      Complex.normSq (Gammaℝ (criticalPoint t))

/-- The remaining sign comparison, written entirely with the completed derivative and gamma. -/
def H2 : Prop := ∀ t ∈ positiveZeroHeights,
  (discrepancy t = 1 ∨ discrepancy t = -1) ↔
    (deriv completedRiemannZeta (criticalPoint t)).im * (Gammaℝ (criticalPoint t)).im < 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a282793.main := by
  intro phase compare t ht
  have hr : 0 < (criticalPoint t).re := by change 0 < (1/2 : ℝ); norm_num
  rw [phase t ht, div_lt_iff₀ (Complex.normSq_pos.mpr (Gammaℝ_ne_zero_of_re_pos hr)), zero_mul]
  exact compare t ht

end OMA.R_oeis_a282793_R1
