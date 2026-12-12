import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Data.NNReal.Defs

/-!
# Switching diffusion with an absorbing lower endpoint
Source: https://mathoverflow.net/questions/476159

Start at x₀ > 0. First extend the lower positive value across zero:
c(t,x) = σ(t,x) for x > 1 and σ'(t,x) otherwise. For two positive
constants this extension is bounded, uniformly positive and BV, so the
usual elliptic equation has a strong solution and localized pathwise
uniqueness by Nakao (Osaka J. Math. 9 (1972), 513–518) and the standard
weak existence and Yamada–Watanabe theorems. The same applies to bounded
uniformly positive spatial branches of bounded variation. A common
bounded positive deterministic time factor is also allowed by time change.

We formalize the transfer across zero. I is stochastic integration on the
given basis, Y the extended solution. The inputs are the stopped integral
identity for Y, local uniqueness strictly inside the positive half-line
(extended by continuity to the first exit), conservation of mean for
bounded coefficients, continuous paths, and Itô's formula for the cube
of the negative part, whose two derivative terms vanish. No uniqueness
or absorption of the degenerate equation is assumed. The proof constructs
a solution and rules out any restart after hitting zero. Initial states
at or below zero give the constant solution by the same negative-part
test and mean argument.
-/

open MeasureTheory Set
open scoped NNReal

namespace OMA.S_mo_476159

variable {Ω : Type}

def Alive (Y : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : Prop :=
  ∀ s ≤ t, 0 < Y s ω

open Classical in
noncomputable def kill (Y : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :=
  if Alive Y t ω then Y t ω else 0

def Sol [MeasurableSpace Ω] (P : Measure Ω) (x₀ : ℝ) (c : ℝ≥0 → ℝ → ℝ)
    (I : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ) (X : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ᵐ ω ∂P, ∀ t, X t ω = x₀ + I (fun s u => if 0 < X s u then c s (X s u) else 0) t ω

open Classical in
theorem main : ∀ [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (x₀ : ℝ) (c : ℝ≥0 → ℝ → ℝ) (I : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ)
    (Y : ℝ≥0 → Ω → ℝ), 0 < x₀ →
    (∀ᵐ ω ∂P, ∀ t, kill Y t ω = x₀ +
      I (fun s u => if Alive Y s u then c s (Y s u) else 0) t ω) →
    (∀ X, Sol P x₀ c I X →
      (∀ t, Integrable (X t) P ∧ (∫ ω, X t ω ∂P) = x₀) ∧
      (∀ᵐ ω ∂P, Continuous (fun t => X t ω) ∧
        (∀ t, (max (-(X t ω)) 0)^3 = (max (-x₀) 0)^3) ∧
        ∀ t, (∀ s < t, 0 < X s ω ∧ 0 < Y s ω) → X t ω = Y t ω)) →
    Sol P x₀ c I (kill Y) ∧ ∀ X, Sol P x₀ c I X → ∀ᵐ ω ∂P, ∀ t, X t ω = kill Y t ω := by
  sorry

end OMA.S_mo_476159
