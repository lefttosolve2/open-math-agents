import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Real-space energies of arbitrary order via the full derivative tensor
Source: https://mathoverflow.net/questions/447599

Write σ=m+s with integer m and 0≤s<1. Use the unitary Fourier transform
with derivative symbol iξ. For each ORDERED m-tuple p let v_p be the
corresponding weak partial derivative of u. The answer is
  ∑_p ∫ |v_p|²                         if s=0,
  (C(n,s)/2) ∑_p ∫∫ |v_p(x)-v_p(y)|²/|x-y|^(n+2s) dx dy  otherwise,
where C(n,s)=4^s Γ(n/2+s)/(π^(n/2)|Γ(-s)|). The constant depends on
normalization, also in the post's order-below-one formula.

We prove the exact reduction to the known orders 0≤s<1 of the question.
F=|û|² and the second integrand uses |v̂_p|²=(∏ ξ_{p(j)}²)F.
Thus by Plancherel or the order-s identity in the question each summand
is precisely the physical-space term just displayed. Ordered indices
automatically give the right multinomial coefficients. Extended integrals
avoid any a priori regularity of the derivatives: finiteness of the left
side implies finiteness of every summand. Equivalently first use test
functions and extend the resulting isometry by completion in the stated
homogeneous energy space. The identity works even without σ<n/2.
-/

open MeasureTheory
open scoped ENNReal
namespace OMA.S_mo_447599

noncomputable def energy {n : ℕ} (μ : Measure (Fin n → ℝ)) (s : ℝ)
    (F : (Fin n → ℝ) → ℝ) := ∫⁻ x, ENNReal.ofReal ((∑ i, x i ^ 2)^s * F x) ∂μ

theorem main : ∀ {n m : ℕ} (μ : Measure (Fin n → ℝ))
    (F : (Fin n → ℝ) → ℝ), Measurable F → (∀ x, 0 ≤ F x) →
    ∀ s : ℝ, 0 ≤ s →
    energy μ (s+m) F =
      ∑ p : Fin m → Fin n, energy μ s (fun x => (∏ j, x (p j)^2)*F x) := by
  sorry

end OMA.S_mo_447599
