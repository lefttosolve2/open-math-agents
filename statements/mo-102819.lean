import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.FieldTheory.Finite.Basic

/-!
# What de Rham cohomology detects on the affine line in characteristic p

Source: https://mathoverflow.net/questions/102819

This gives an explicit use of the Kähler de Rham complex over a finite
field, addressing the second question. For the affine line over the
prime field, the degree-zero differential detects exactly the
polynomials that factor through Frobenius. The first cohomology gives
an exact criterion for algebraic integration: in the identification
of one-forms with polynomial coefficients times dX, each class has a
unique representative supported in the degrees p-1, 2p-1, 3p-1, … .
-/

namespace OMA.S_mo_102819

open Polynomial KaehlerDifferential

theorem main : ∀ (p : ℕ) [Fact p.Prime],
    (∀ f : (ZMod p)[X], D (ZMod p) (ZMod p)[X] f = 0 ↔
      ∃ g : (ZMod p)[X], f = g ^ p) ∧
    (∀ g : (ZMod p)[X], ∃! r : (ZMod p)[X],
      (∀ n : ℕ, ¬ p ∣ n + 1 → r.coeff n = 0) ∧
      ∃ f : (ZMod p)[X], g = derivative f + r) := by
  sorry

end OMA.S_mo_102819
