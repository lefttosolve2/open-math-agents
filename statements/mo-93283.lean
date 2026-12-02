import Mathlib
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace OMA.S_mo_93283

abbrev γ := gaussianReal 0 1
abbrev incrementsLaw := γ.prod γ

/-- Integration on (0,1] with coefficient one, then (1,2] with coefficient
a(B₁). The two input variables are the independent unit-time increments. -/
def model (a : ℝ → ℝ) (s : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (s*(z.1+a z.1*z.2), s^2*(1+(a z.1)^2))

def gate (x : ℝ) : ℝ := if 0<x then 1 else 0

def event : Set (ℝ × ℝ) := Iio 0 ×ˢ ({1}: Set ℝ)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

def increments (B : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ × ℝ := (B 1 ω,B 2 ω - B 1 ω)

/-- Joint law for two predictable unit steps and a witness to its dependence on
the coupling. The common coefficient is one on the first step and the gate on the
second. Its quadratic variation is identical for the two Brownian drivers. -/
theorem main :
    (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ),
      IsPreBrownianReal B P → ∀ a : ℝ → ℝ, Measurable a → ∀ s : ℝ,
      HasLaw (model a s ∘ increments B) (incrementsLaw.map (model a s)) P) ∧
    (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ),
      IsBrownianReal B P → IsBrownianReal (-B) P ∧
      (∀ ω, (model gate 1 (increments B ω)).2 = (model gate (-1) (increments B ω)).2) ∧
      P.map (model gate 1 ∘ increments B) ≠ P.map (model gate (-1) ∘ increments B)) ∧
    (incrementsLaw.map (model gate 1)) event = γ (Iio 0) ∧
    (incrementsLaw.map (model gate (-1))) event = 0 ∧ γ.real (Iio 0)=1/2 := by
  sorry
end OMA.S_mo_93283
