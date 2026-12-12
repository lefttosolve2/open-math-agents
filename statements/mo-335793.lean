import Mathlib

/-!
# Left-passage cutoffs for chordal SLE₈

Source: https://mathoverflow.net/questions/335793
Credit: @treybeathard-jpg

A fixed interior point has no terminal Loewner side at parameter 8.
Height and conformal radius cutoffs give a probability limit of one half.
Asymmetric scale exits demonstrate the dependence on the cutoff rule.
The one-point SLE is written by its additive Brownian integral equation.
-/

namespace OMA.S_mo_335793

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

abbrev TraceCoordinates (Ω : Type*) := ℝ → Ω → ℝ

def LoewnerPoint (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ)
    (x₀ y₀ : ℝ) (X Y : TraceCoordinates Ω) (ζ : Ω → ℝ) : Prop :=
  Measurable ζ ∧ Measurable (Function.uncurry X) ∧ Measurable (Function.uncurry Y) ∧
  ∀ᵐ ω ∂P, 0 < ζ ω ∧
    ContinuousOn (fun t => X t ω) (Icc 0 (ζ ω)) ∧
    ContinuousOn (fun t => Y t ω) (Icc 0 (ζ ω)) ∧
    X (ζ ω) ω = 0 ∧ Y (ζ ω) ω = 0 ∧
    ∀ t ∈ Ico 0 (ζ ω),
      0 < Y t ω ∧
      X t ω = x₀ - Real.sqrt 8 * B t.toNNReal ω +
        (∫ s in (0 : ℝ)..t, 2 * X s ω / ((X s ω)^2 + (Y s ω)^2)) ∧
      Y t ω = y₀ -
        (∫ s in (0 : ℝ)..t, 2 * Y s ω / ((X s ω)^2 + (Y s ω)^2))

noncomputable def heightTime (Y : TraceCoordinates Ω) (ζ : Ω → ℝ)
    (y₀ ell : ℝ) (ω : Ω) : ℝ :=
  sInf {t : ℝ | t ∈ Icc 0 (ζ ω) ∧ Y t ω ≤ y₀ * Real.exp (-ell)}

noncomputable def ratioAtHeight (X Y : TraceCoordinates Ω) (ζ : Ω → ℝ)
    (y₀ ell : ℝ) (ω : Ω) : ℝ :=
  let t := heightTime Y ζ y₀ ell ω
  X t ω / Y t ω

noncomputable def hyperbolicAtHeight (X Y : TraceCoordinates Ω) (ζ : Ω → ℝ)
    (y₀ ell : ℝ) (ω : Ω) : ℝ :=
  Real.arsinh (ratioAtHeight X Y ζ y₀ ell ω)

noncomputable def upperExit (U : ℝ → Ω → ℝ) (a b : ℝ) : Set Ω :=
  {ω | let t := sInf {t : ℝ | 0 ≤ t ∧ (U t ω ≤ a ∨ b ≤ U t ω)}
       b ≤ U t ω}

/-- The logarithmic decrease in conformal radius as a function of logarithmic height. -/
noncomputable def conformalClock (U : ℝ → Ω → ℝ) (ell : ℝ) (ω : Ω) : ℝ :=
  ∫ s in (0 : ℝ)..ell, 2 / (Real.cosh (U s ω))^2

noncomputable def conformalSignChance (P : Measure Ω)
    (U : ℝ → Ω → ℝ) (r : ℝ) : ℝ :=
  (P {ω | let t := sInf {t : ℝ | 0 ≤ t ∧ r ≤ conformalClock U t ω}
          0 < U t ω}).toReal

noncomputable def normalCdf (x : ℝ) : ℝ :=
  ((gaussianReal 0 1) (Iic x)).toReal

def CriticalCutoffLaws (P : Measure Ω) (x₀ y₀ : ℝ)
    (X Y : TraceCoordinates Ω) (ζ : Ω → ℝ) : Prop :=
  let u₀ := Real.arsinh (x₀ / y₀)
  let U := hyperbolicAtHeight X Y ζ y₀
  IsBrownianReal (fun (ell : ℝ≥0) (ω : Ω) => (U ell ω - u₀) / 2) P ∧
  (∀ᵐ ω ∂P, ∀ C > 0, ∀ s < ζ ω,
    (∃ t ∈ Ioo (max 0 s) (ζ ω), C < X t ω / Y t ω) ∧
    (∃ t ∈ Ioo (max 0 s) (ζ ω), X t ω / Y t ω < -C)) ∧
  (∀ ell > 0, (P {ω | 0 < U ell ω}).toReal = normalCdf (u₀ / (2 * Real.sqrt ell))) ∧
  Tendsto (fun ell : ℝ => (P {ω | 0 < U ell ω}).toReal) atTop (𝓝 (1 / 2)) ∧
  (∀ a b : ℝ, a < x₀ / y₀ → x₀ / y₀ < b →
    (P (upperExit U (Real.arsinh a) (Real.arsinh b))).toReal =
      (u₀ - Real.arsinh a) / (Real.arsinh b - Real.arsinh a)) ∧
  (∀ α : ℝ, 0 < α →
    Tendsto (fun M : ℝ => (P (upperExit U (Real.arsinh (-(M^α))) (Real.arsinh M))).toReal)
      atTop (𝓝 (α / (1 + α)))) ∧
  (∀ᵐ ω ∂P, Tendsto (fun t => conformalClock U t ω) atTop atTop) ∧
  Tendsto (conformalSignChance P U) atTop (𝓝 (1 / 2)) ∧
  Tendsto (fun r : ℝ => Real.exp (2 * r) * (conformalSignChance P U r - 1 / 2))
    atTop (𝓝 ((3 / 4) * Real.tanh u₀))

theorem main :
    ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P →
      ∀ (x₀ y₀ : ℝ), 0 < y₀ →
      (∃ (X Y : TraceCoordinates Ω) (ζ : Ω → ℝ), LoewnerPoint P B x₀ y₀ X Y ζ) ∧
      (∀ (X Y : TraceCoordinates Ω) (ζ : Ω → ℝ), LoewnerPoint P B x₀ y₀ X Y ζ →
        CriticalCutoffLaws P x₀ y₀ X Y ζ) := by
  sorry

end OMA.S_mo_335793
