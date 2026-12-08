import Mathlib

/-!
# Disintegration of a push-forward measure along a graph map
Source: https://mathoverflow.net/questions/343887

Let `μ` be a probability measure on `ℝ^d`, `T : ℝ^d → ℝ^d` measurable and
`γ = (id, T)_* μ`.  Let `h` be a measurable map on `ℝ^d × ℝ^d`.  The asker wonders whether the
disintegration `γ_y` of `γ` along `(h, h_* γ)` has the form `γ_y = (id, T)_* ω_y`, where `ω_y` is a
disintegration of `μ` (along `h ∘ (id, T)`).

A disintegration of a probability measure `γ` along `h : Ω → Y` is a Markov kernel `κ : Y → Ω`
such that, for `h_* γ`-almost every `y`, `κ y` is concentrated on the fibre `h⁻¹{y}`, and
`γ A = ∫ κ y A d(h_* γ)(y)` for all measurable `A`.

The claim: (1) if `ω` disintegrates `μ` along `h ∘ (id, T)` then `(id, T)_* ω_y` disintegrates `γ`
along `h`; (2) conversely every disintegration `κ` of `γ` along `h` is, for almost every `y`, of the
form `(id, T)_* ω_y` for a disintegration `ω` of `μ` along `h ∘ (id, T)`.
-/

namespace OMA.S_mo_343887

open MeasureTheory ProbabilityTheory

/-- `κ` is a disintegration of `γ` along `h`. -/
def IsDisint {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    (γ : Measure Ω) (h : Ω → Y) (κ : Kernel Y Ω) : Prop :=
  IsMarkovKernel κ ∧ (∀ᵐ y ∂(γ.map h), κ y (h ⁻¹' {y}) = 1) ∧
    ∀ A : Set Ω, MeasurableSet A → γ A = ∫⁻ y, κ y A ∂(γ.map h)

theorem main : ∀ (d : ℕ) (Y : Type) [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (_ : Measurable T)
    (h : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → Y) (_ : Measurable h),
    (∀ ω : Kernel Y (EuclideanSpace ℝ (Fin d)),
      IsDisint μ (fun x => h (x, T x)) ω →
        IsDisint (μ.map (fun x => (x, T x))) h (ω.map (fun x => (x, T x)))) ∧
    (∀ κ : Kernel Y (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
      IsDisint (μ.map (fun x => (x, T x))) h κ →
        ∃ ω : Kernel Y (EuclideanSpace ℝ (Fin d)),
          IsDisint μ (fun x => h (x, T x)) ω ∧
          ∀ᵐ y ∂((μ.map (fun x => (x, T x))).map h), κ y = (ω y).map (fun x => (x, T x))) := by
  sorry

end OMA.S_mo_343887
