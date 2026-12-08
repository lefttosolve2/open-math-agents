import Mathlib

/-!
# Does the theorem in Sobolev spaces hold on the subset?

Source: https://mathoverflow.net/questions/419957
Credit: @bufoproover

Let N be a positive integer. Use real Euclidean space with coordinates indexed
by `Fin N` and with Lebesgue measure. The space H¹ = W^{1,2} consists of
functions in L² whose weak gradient is in L². The space D^{1,2} instead
requires the function to be in L⁶ and its weak gradient in L². As printed,
both D_r and H_r consist of members of H¹ with a representative depending
only on the distance to the origin. For a radial representative, a single
profile f satisfies u(x) = f(‖x‖) at every point x.

Theorem 3.1.5 as quoted says that for each nonnegative u in D^{1,2} there
is a nonnegative u* in D_r with no greater integral of the squared gradient
norm and with the same integral of the p-th power of the absolute value for
every real p > 1, all over the whole space. The post notes that if u is in
H¹ then u* is in H_r.

The question is whether the same conclusion holds when all the displayed
integrals are taken over the same Lebesgue-measurable subset Ω, without
changing the whole-space membership requirements. The post motivates the
question by asserting equality of the whole-space and restricted L^q and
W^{1,p} norms; those assertions are not imposed as additional hypotheses.
One radial u* must work for every p > 1. Nonnegativity is understood almost
everywhere, weak gradients are taken on the whole space, and the integrals of
the p-th powers may be infinite.
-/

namespace OMA.S_mo_419957

open MeasureTheory
open scoped ContDiff

abbrev E (N : ℕ) := EuclideanSpace ℝ (Fin N)

def IsRadial {N : ℕ} (u : E N → ℝ) : Prop :=
  ∃ f : ℝ → ℝ, ∀ x : E N, u x = f ‖x‖

def IsWeakGradient {N : ℕ} (u : E N → ℝ) (g : E N → E N) : Prop :=
  LocallyIntegrable u volume ∧ LocallyIntegrable g volume ∧
    ∀ φ : E N → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∀ v : E N,
        (∫ x, u x * (fderiv ℝ φ x) v) =
          -(∫ x, (@Inner.inner ℝ (E N) _ (g x) v) * φ x)

theorem main :
    ∀ (N : ℕ), 0 < N →
      ∀ (Ω : Set (E N)), NullMeasurableSet Ω volume →
        ∀ (u : E N → ℝ) (g : E N → E N),
          MemLp u 6 volume → IsWeakGradient u g → MemLp g 2 volume →
          (∀ᵐ x ∂volume, 0 ≤ u x) →
          ∃ (uStar : E N → ℝ) (gStar : E N → E N),
            MemLp uStar 2 volume ∧ IsWeakGradient uStar gStar ∧
            MemLp gStar 2 volume ∧ IsRadial uStar ∧
            (∀ᵐ x ∂volume, 0 ≤ uStar x) ∧
            (∫ x in Ω, ‖gStar x‖ ^ (2 : ℕ)) ≤
              (∫ x in Ω, ‖g x‖ ^ (2 : ℕ)) ∧
            (∀ p : ℝ, 1 < p →
              (∫⁻ x in Ω, ENNReal.ofReal (Real.rpow (|uStar x|) p)) =
                (∫⁻ x in Ω, ENNReal.ofReal (Real.rpow (|u x|) p))) := by
  sorry

end OMA.S_mo_419957
