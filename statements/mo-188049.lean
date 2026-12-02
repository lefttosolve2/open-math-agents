import Mathlib

/-!
# Distribution of the alpha-parameter of a 2x2 Haar-distributed unitary matrix

Source: https://mathoverflow.net/questions/188049

Any 2x2 unitary matrix U can be parametrized as
  U = diag(1, exp(i * β₁)) * [[cos α, -sin α], [sin α, cos α]] * diag(exp(i * β₂), exp(i * β₃))
with a unique α ∈ [0, π/2] (namely α = arcsin ‖U 0 1‖).
When U is distributed according to the Haar probability measure on U(2), the distribution of α
is the probability measure on [0, π/2] with density sin(2α) dα.
-/

namespace OMA.S_mo_188049

open MeasureTheory

/-- The standard 2x2 unitary parametrization matrix in terms of `(α, β₁, β₂, β₃)`. -/
noncomputable def paramMatrix (α β₁ β₂ β₃ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, Complex.exp (Complex.I * β₁)] *
    !![(Real.cos α : ℂ), -(Real.sin α : ℂ); (Real.sin α : ℂ), (Real.cos α : ℂ)] *
    !![Complex.exp (Complex.I * β₂), 0; 0, Complex.exp (Complex.I * β₃)]

/-- The unique `α ∈ [0, π/2]` parameter of a 2x2 unitary matrix `U`. -/
noncomputable def alphaParam (U : Matrix.unitaryGroup (Fin 2) ℂ) : ℝ :=
  Real.arcsin ‖U.1 0 1‖

theorem main :
    (∀ U : Matrix.unitaryGroup (Fin 2) ℂ,
      alphaParam U ∈ Set.Icc 0 (Real.pi / 2) ∧
        (∃ β₁ β₂ β₃ : ℝ, U.1 = paramMatrix (alphaParam U) β₁ β₂ β₃) ∧
        (∀ α ∈ Set.Icc 0 (Real.pi / 2), ∀ β₁ β₂ β₃ : ℝ,
          U.1 = paramMatrix α β₁ β₂ β₃ → α = alphaParam U)) ∧
    (∀ [MeasurableSpace (Matrix.unitaryGroup (Fin 2) ℂ)]
        [BorelSpace (Matrix.unitaryGroup (Fin 2) ℂ)]
        (μ : Measure (Matrix.unitaryGroup (Fin 2) ℂ))
        [IsProbabilityMeasure μ] [μ.IsHaarMeasure],
      Measure.map alphaParam μ =
        (volume.restrict (Set.Icc 0 (Real.pi / 2))).withDensity
          (fun t => ENNReal.ofReal (Real.sin (2 * t)))) := by
  sorry

end OMA.S_mo_188049
