import Mathlib

/-!
# Regularity of John's ellipsoid

Source: https://mathoverflow.net/questions/317277
Credit: @bufoproover

Let E be a finite-dimensional real Banach space, and let N be the set of all
norms on its underlying real vector space. For two norms p and q with closed
unit balls Bₚ and B_q, define d(p, q) to be the natural logarithm of the least
real t ≥ 1 such that Bₚ ⊆ t • B_q and B_q ⊆ t • Bₚ, where scaling is about
the origin. This least t is attained, so the definition uses the infimum of
the admissible scalars.

The John ellipsoid of a norm is the unique ellipsoid of maximal Haar measure
contained in its closed unit ball. An ellipsoid is a set of the form
{x | Q (x - c) ≤ 1}, where c ranges over E and Q ranges over the positive
definite real quadratic forms on E. Use any fixed additive Haar measure on
the Borel sets of E. The John ellipsoid is centered at the origin and is the
closed unit ball of an inner product norm, giving a map J from N to N.

The source notes that J is continuous and asks whether it is Hölder or
Lipschitz. If not, it asks whether better regularity holds on a large subset
of N, such as the norms with finitely faceted polytopal unit balls, or in a
closely related metric space. The statement below is the suggested affirmative
Lipschitz answer: for each fixed E, a single nonnegative real constant bounds
d(J(p), J(q)) by that constant times d(p, q) for all p and q in N, with no
restriction on their distance.
-/

namespace OMA.S_mo_317277

open MeasureTheory
open scoped Pointwise

abbrev VectorNorm (E : Type*) [AddCommGroup E] [Module ℝ E] :=
  {p : Seminorm ℝ E // ∀ x : E, p x = 0 → x = 0}

def unitBall {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : VectorNorm E) : Set E :=
  {x | p.val x ≤ 1}

noncomputable def normDistance {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p q : VectorNorm E) : ℝ :=
  Real.log (sInf {t : ℝ | 1 ≤ t ∧
    unitBall p ⊆ t • unitBall q ∧ unitBall q ⊆ t • unitBall p})

def ellipsoid {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c : E) (Q : QuadraticForm ℝ E) : Set E :=
  {x | Q (x - c) ≤ 1}

def IsJohnEllipsoid {E : Type*} [AddCommGroup E] [Module ℝ E] [MeasurableSpace E]
    (μ : Measure E) (B A : Set E) : Prop :=
  (∃ (c : E) (Q : QuadraticForm ℝ E), QuadraticMap.PosDef Q ∧ A = ellipsoid c Q) ∧
    A ⊆ B ∧
    ∀ (c : E) (Q : QuadraticForm ℝ E), QuadraticMap.PosDef Q →
      ellipsoid c Q ⊆ B → μ (ellipsoid c Q) ≤ μ A

theorem main : ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (J : VectorNorm E → VectorNorm E)
    (hJ : ∀ p, IsJohnEllipsoid μ (unitBall p) (unitBall (J p))),
    ∃ L : ℝ, 0 ≤ L ∧ ∀ p q : VectorNorm E,
      normDistance (J p) (J q) ≤ L * normDistance p q := by
  sorry

end OMA.S_mo_317277
