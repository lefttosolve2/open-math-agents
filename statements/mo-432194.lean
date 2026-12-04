import Mathlib

/-!
# MathOverflow 432194: What exactly is the relationship between Donsker-Varadhan variational formula and the Laplace principle?

Source: https://mathoverflow.net/questions/432194
Credit: @YevhenDiachenko0

The precise question of the post: with `μ^{ε,*}` the optimizers of `sup_{μ∼μ0^ε} {E_μ[f] - ε D_KL(μ‖μ0^ε)}`
and `ω*` an optimizer of `sup_ω {f(ω) - I(ω)}`, is it true that `E_{μ^{ε,*}}[f] → f(ω*)` and
`ε D_KL(μ^{ε,*}‖μ0^ε) → I(ω*)` as `ε → 0`? We state: both limits hold at every optimizer iff `f` takes
one value on the set of optimizers (e.g. when `ω*` is unique), and each of the two limits fails in
general (second and third parts).
Conventions: `ε → 0⁺` is `𝓝[>] 0`; `μ0 ε` is a probability measure for every real `ε`; `I : Ω → [0,∞]` is
a good rate function (lower semicontinuous, compact sublevel sets), the standard convention of
Dupuis–Ellis for the Laplace principle, which is the post's definition with the supremum in `EReal`;
`f` is bounded continuous; `D_KL` is Mathlib's `klDiv` (so `ε D_KL` is `ENNReal.ofReal ε * klDiv`); and
`μ^{ε,*}` is the Gibbs measure `e^{f/ε} μ0^ε / E[e^{f/ε}]` (Mathlib's `tilted`), which the post itself
identifies as the (unique) optimizer of the measure supremum.
-/

open MeasureTheory Filter Topology InformationTheory
open scoped ENNReal BoundedContinuousFunction

namespace OMA.S_mo_432194

/-- `ω` is an optimizer of `sup_ω (f ω - I ω)` (computed in `EReal`, since `I` may take the value `∞`). -/
def IsOpt {Ω : Type} (f : Ω → ℝ) (I : Ω → ℝ≥0∞) (ω : Ω) : Prop :=
  ∀ ω', ((f ω' : EReal) - (I ω' : EReal)) ≤ (f ω : EReal) - (I ω : EReal)

/-- The probability measures `μ0 ε` satisfy the Laplace principle (as defined in the post) with the
good rate function `I` (lower semicontinuous, with compact sublevel sets `{I ≤ M}`). -/
def GoodLaplace {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω] (μ0 : ℝ → Measure Ω)
    (I : Ω → ℝ≥0∞) : Prop :=
  (∀ ε, IsProbabilityMeasure (μ0 ε)) ∧ LowerSemicontinuous I ∧
    (∀ M : NNReal, IsCompact {ω | I ω ≤ M}) ∧
    ∀ g : Ω →ᵇ ℝ, Tendsto
      (fun ε : ℝ => ((ε * Real.log (∫ ω, Real.exp (g ω / ε) ∂(μ0 ε)) : ℝ) : EReal))
      (𝓝[>] 0) (𝓝 (⨆ ω, ((g ω : EReal) - (I ω : EReal))))

/-- The first limit asked about: `E_{μ^{ε,*}}[f] → f(ω₀)`, where `μ^{ε,*} = e^{f/ε} μ0 ε / E_{μ0 ε}[e^{f/ε}]`
is the optimizer of the measure supremum. -/
def ClaimMean {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω] (μ0 : ℝ → Measure Ω)
    (f : Ω →ᵇ ℝ) (ω₀ : Ω) : Prop :=
  Tendsto (fun ε => ∫ ω, f ω ∂((μ0 ε).tilted (fun ω => f ω / ε))) (𝓝[>] 0) (𝓝 (f ω₀))

/-- The second limit asked about: `ε D_KL(μ^{ε,*} ‖ μ0 ε) → I(ω₀)`. -/
def ClaimKL {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω] (μ0 : ℝ → Measure Ω)
    (I : Ω → ℝ≥0∞) (f : Ω →ᵇ ℝ) (ω₀ : Ω) : Prop :=
  Tendsto (fun ε => ENNReal.ofReal ε * klDiv ((μ0 ε).tilted (fun ω => f ω / ε)) (μ0 ε))
    (𝓝[>] 0) (𝓝 (I ω₀))

theorem main :
    (∀ (Ω : Type) [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
      (μ0 : ℝ → Measure Ω) (I : Ω → ℝ≥0∞), GoodLaplace μ0 I → ∀ f : Ω →ᵇ ℝ,
        ((∀ ω₀, IsOpt f I ω₀ → ClaimMean μ0 f ω₀ ∧ ClaimKL μ0 I f ω₀) ↔
          (∀ ω₁ ω₂, IsOpt f I ω₁ → IsOpt f I ω₂ → f ω₁ = f ω₂))) ∧
    ¬ (∀ (Ω : Type) [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
      (μ0 : ℝ → Measure Ω) (I : Ω → ℝ≥0∞), GoodLaplace μ0 I →
        ∀ (f : Ω →ᵇ ℝ) (ω₀ : Ω), IsOpt f I ω₀ → ClaimMean μ0 f ω₀) ∧
    ¬ (∀ (Ω : Type) [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
      (μ0 : ℝ → Measure Ω) (I : Ω → ℝ≥0∞), GoodLaplace μ0 I →
        ∀ (f : Ω →ᵇ ℝ) (ω₀ : Ω), IsOpt f I ω₀ → ClaimKL μ0 I f ω₀) := by
  sorry

end OMA.S_mo_432194
