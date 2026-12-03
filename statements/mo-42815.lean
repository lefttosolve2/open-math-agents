import Mathlib.NumberTheory.ModularForms.QExpansion

/-!
# How many Hecke operators span the Hecke algebra?

Source: https://mathoverflow.net/questions/42815

For every congruence subgroup of `SL(2, ℤ)` of index `d` and every positive integer
weight `k`, the positive-index Fourier coefficients through `16 * k * d^3` at infinity
determine a complex modular form. The local parameter uses the least positive
translation in the subgroup, so coefficient zero is the constant term even at an
irregular cusp. The vanishing criterion imposes no condition on that coefficient.
-/

open scoped MatrixGroups
open UpperHalfPlane

namespace OMA.S_mo_42815

theorem main :
    ∀ (Γ : Subgroup SL(2, ℤ)), CongruenceSubgroup.IsCongruenceSubgroup Γ →
      ∀ (k : ℕ), 1 ≤ k →
        ∀ (f : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) (k : ℤ)),
          (∀ n : ℕ, 1 ≤ n → n ≤ 16 * k * Γ.index ^ 3 →
            (qExpansion (Γ : Subgroup (GL (Fin 2) ℝ)).strictWidthInfty f).coeff n = 0) →
          f = 0 := by
  sorry

end OMA.S_mo_42815
