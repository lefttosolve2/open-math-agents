import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Localizing a compensated jump SDE without bounding the overshoot
Source: https://mathoverflow.net/questions/492260

Pathwise uniqueness for two solutions with the same initial value and
noise. ν is restricted to the small marks. The stochastic inputs are
spelled out as stopped second-moment estimates since the compensated
Poisson integral is not a Mathlib primitive. Take τ n to be common exits
from balls of radius n. Before exit the states are bounded. At exit they
need not be: small marks need not give bounded jumps.

D and J denote the stopped drift and compensated integral differences.
Their bounds are Cauchy–Schwarz in time and the compensated Poisson
isometry, each using the combined coefficient energy as an upper bound.
Left limits and inclusion of the endpoint make no difference in the
dt integrals for càdlàg paths. The integrable energy also gives L²
continuity of stopped differences by the same increment estimates.
Use constant extension to negative times. No boundedness of the stopped
values themselves is used. We prove the Lipschitz comparison, Gronwall
step, removal of stops and indistinguishability.
-/

open MeasureTheory Set

namespace OMA.S_mo_492260

variable {Ω E Z : Type} [MeasurableSpace Ω] [NormedAddCommGroup E] [MeasurableSpace Z]

noncomputable def cost (ν : Measure Z) (b : E → E) (a : E → Z → E) (x y : E) :=
  ‖b x - b y‖ ^ 2 + ∫ z, ‖a x z - a y z‖ ^ 2 ∂ν

noncomputable def gap (X Y : ℝ → Ω → E) (τ : Ω → ℝ) (t : ℝ) (ω : Ω) :=
  X (min t (τ ω)) ω - Y (min t (τ ω)) ω

noncomputable def active (c : E → E → ℝ) (X Y : ℝ → Ω → E)
    (τ : Ω → ℝ) (t : ℝ) (ω : Ω) :=
  if t < τ ω then c (X t ω) (Y t ω) else 0

def Estimates (P : Measure Ω) (c : E → E → ℝ) (X Y : ℝ → Ω → E)
    (τ : Ω → ℝ) : Prop :=
  let d := gap X Y τ
  let g := active c X Y τ
  let G := fun t => ∫ ω, g t ω ∂P
  Continuous (fun t => ∫ ω, ‖d t ω‖ ^ 2 ∂P) ∧
  ∀ t : ℝ, 0 ≤ t →
    Integrable (fun ω => ‖d t ω‖ ^ 2) P ∧ Integrable (g t) P ∧
    IntervalIntegrable G volume 0 t ∧
    ∃ D J : Ω → E, (∀ᵐ ω ∂P, d t ω = D ω + J ω) ∧
      Integrable (fun ω => ‖D ω‖ ^ 2) P ∧ Integrable (fun ω => ‖J ω‖ ^ 2) P ∧
      (∫ ω, ‖D ω‖ ^ 2 ∂P) ≤ t * ∫ s in (0 : ℝ)..t, G s ∧
      (∫ ω, ‖J ω‖ ^ 2 ∂P) ≤ ∫ s in (0 : ℝ)..t, G s

theorem main : ∀ (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure Z)
    (b : E → E) (a : E → Z → E) (X Y : ℝ → Ω → E) (τ : ℕ → Ω → ℝ),
    (∀ n : ℕ, ∃ L : ℝ, 0 ≤ L ∧ ∀ x y, ‖x‖ ≤ n → ‖y‖ ≤ n →
      cost ν b a x y ≤ L * ‖x - y‖ ^ 2) →
    (∀ n t, 0 ≤ t → ∀ᵐ ω ∂P, t < τ n ω → ‖X t ω‖ ≤ n ∧ ‖Y t ω‖ ≤ n) →
    (∀ n, Estimates P (cost ν b a) X Y (τ n)) →
    (∀ᵐ ω ∂P, ∀ t : ℝ, ∃ n, t ≤ τ n ω) →
    (∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t →
      ContinuousWithinAt (fun s => X s ω) (Ici t) t ∧
      ContinuousWithinAt (fun s => Y s ω) (Ici t) t) →
    ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → X t ω = Y t ω := by
  sorry

end OMA.S_mo_492260
