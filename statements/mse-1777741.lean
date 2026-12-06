import Mathlib

/-!
# Polynomials of degree below deg m that are congruent mod m are equal

The question: in `K[x]`, `m` has degree at least `1`, and `f, g` have degree less than `deg m`; prove that `f ≡ g (mod m)` implies `f = g` (the later parts on residue classes and `ℝ[x]/(x² + 1)` are not formalized). `m` divides `f − g`, whose degree is below `deg m`, so `f − g = 0`.

Source: https://math.stackexchange.com/questions/1777741
-/

namespace OMA.S_mse_1777741

theorem main : ∀ (K : Type) [Field K] (m f g : Polynomial K), 1 ≤ m.degree → f.degree < m.degree → g.degree < m.degree → m ∣ f - g → f = g := by
  sorry

end OMA.S_mse_1777741
