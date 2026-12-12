import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-!
# Can one minimize over a common change of coordinates and an adapted map?
Source: https://mathoverflow.net/questions/251389 by AB_IM. Solution by @siddsg7.

KL is between the laws at the specified time, so the outside expectation
of its square is redundant. Use the variational definition of KL:
sup over bounded Borel f of E_P[f] + 1 − E_Q[exp f]. This is the usual
Gibbs variational formula: optimizing the additive constant in f gives
E_P[f] − log E_Q[exp f]. The zero test allows clipping negative scores.
It includes infinite divergences. No density or absolute continuity is assumed.

For any fixed process and penalty, project the feasible pairs onto g.
Invariance under any common bimeasurable bijection (in particular continuous
bijections between Polish spaces) leaves exactly the infimum over that projection.
But even in dimension one there need not be a minimizer. Use zero drift and
diffusion and X_t = X_0, with X_0 of law μ, included in the initial sigma field
independently of the driving noise. For example give mass 2^(-n-1) to each
natural n. The proof works for EVERY unbounded law with an atom at zero.

Take horizon one, ε = 0. On each path the integrand is constant, hence its
time integral is exactly the penalty below. Use the fixed smooth functional
P(φ,z) = expNegInvGlue(z²−1) of the stated inputs φ and z = φ⁻¹(g(X_t)).
It ignores its first input. Thus all feasible g have essentially bounded
image, yet dilating φ and folding just the tail to zero drives KL to zero.
-/

namespace OMA.S_mo_251389
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

def KL {Ω H : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    (μ : Measure Ω) (Y X : Ω → H) : ℝ≥0∞ :=
  ⨆ (f : H → ℝ) (_ : Measurable f ∧ ∃ c : ℝ, ∀ x, |f x| ≤ c),
    ENNReal.ofReal (∫ x, (f (Y x) + 1 - Real.exp (f (X x))) ∂μ)

def penalty (z : ℝ) := expNegInvGlue (z^2 - 1)

def allowed (μ : Measure ℝ) (φ : ℝ ≃ᵐ ℝ) (g : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 φ ∧ Measurable g ∧ ∀ᵐ x ∂μ, penalty (φ.symm (g x)) ≤ 0

def cost (μ : Measure ℝ) (φ : ℝ ≃ᵐ ℝ) (g : ℝ → ℝ) : ℝ≥0∞ :=
  KL μ (φ ∘ g) φ ^ 2

def tail (r : ℝ) := {x : ℝ | r < |x|}

def foldTail (r x : ℝ) := if r < |x| then 0 else x

def Claim : Prop :=
  (∀ {Ω H K : Type} [MeasurableSpace Ω] [MeasurableSpace H] [MeasurableSpace K]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → H)
    (A : (H ≃ᵐ K) → (H → H) → Prop),
    (⨅ φ, ⨅ g, ⨅ (_ : A φ g), KL μ (φ ∘ g ∘ X) (φ ∘ X) ^ 2) =
    (⨅ g, ⨅ (_ : ∃ φ, A φ g), KL μ (g ∘ X) X ^ 2)) ∧
  ContDiff ℝ ∞ penalty ∧
  ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
    0 < μ.real {0} → (∀ r : ℝ, 0 < μ.real (tail r)) →
    (∀ φ g, allowed μ φ g → 0 < cost μ φ g) ∧
    (∀ r : ℝ, ∀ hr : 0 < r, μ.real (tail r) ≤ μ.real {0} →
      allowed μ (MeasurableEquiv.mulLeft₀ r hr.ne') (foldTail r) ∧
      cost μ (MeasurableEquiv.mulLeft₀ r hr.ne') (foldTail r) ≤
        (ENNReal.ofReal (2 * μ.real (tail r))) ^ 2) ∧
    (⨅ φ, ⨅ g, ⨅ (_ : allowed μ φ g), cost μ φ g) = 0

theorem main : Claim := by
  sorry
end
end OMA.S_mo_251389
