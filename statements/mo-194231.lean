import Mathlib

/-!
# What is the Fourier transform of this function?

Source: https://mathoverflow.net/questions/194231

For `t > 0` and `-1/2 < α < 1`, `-1/2 < β < 1`, `α + β > 1/2`, let
`f(x₁, x₂) = |x₁ x₂|^{-α/2} ∫_ℝ ((e^{it(x₁+u)} - 1)/(i(x₁+u)))`
`  ((e^{it(x₂-u)} - 1)/(i(x₂-u))) |u|^{-β} du`.
We state that `f ∈ L²(ℝ²)` and give the explicit closed-form integral expression for its
`L²`-defined Fourier transform `f̂(w₁, w₂) = ∫_{ℝ²} f(x₁, x₂) e^{-i(x₁ w₁ + x₂ w₂)} dx₁ dx₂`
across all five parameter regimes, including the negative-exponent cases `α > 1/2, β < 0`
and `α < 0, β > 1/2`.
-/

namespace OMA.S_mo_194231

open MeasureTheory

/-- The Riesz Fourier constant `c(γ) = 2 Γ(1 - γ) sin(π γ / 2)` for `γ ∈ (-1, 1) \ {0}`. -/
noncomputable def rieszConst (γ : ℝ) : ℝ :=
  2 * Real.Gamma (1 - γ) * Real.sin (Real.pi * γ / 2)

/-- The function `f(x₁, x₂)` from MathOverflow 194231 on `ℝ² = EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def targetFn (t α β : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ((|x 0 * x 1| ^ (-α / 2) : ℝ) : ℂ) *
    ∫ u : ℝ,
      ((Complex.exp (Complex.I * (t : ℂ) * ((x 0 + u : ℝ) : ℂ)) - 1) /
        (Complex.I * ((x 0 + u : ℝ) : ℂ))) *
      ((Complex.exp (Complex.I * (t : ℂ) * ((x 1 - u : ℝ) : ℂ)) - 1) /
        (Complex.I * ((x 1 - u : ℝ) : ℂ))) *
      ((|u| ^ (-β) : ℝ) : ℂ)

/-- Auxiliary correlation function used in the `α > 1/2, β < 0` regime. -/
noncomputable def psiKernel (t α w₁ w₂ ξ : ℝ) : ℝ :=
  ∫ v : ℝ,
    (Set.Ioo 0 t).indicator (fun s => |s - w₁| ^ (α / 2 - 1)) (v + ξ) *
    (Set.Ioo 0 t).indicator (fun s => |s - w₂| ^ (α / 2 - 1)) v

/-- Auxiliary Riesz kernel on `(0, t)²` used in the `α ≤ 0, β > 1/2` regimes. -/
noncomputable def boxRiesz (t β u v : ℝ) : ℝ :=
  if u ∈ Set.Ioo 0 t ∧ v ∈ Set.Ioo 0 t then |u - v| ^ (β - 1) else 0

/-- Explicit closed-form expression for the `L²`-defined Fourier transform
`f̂(w₁, w₂) = ∫_{ℝ²} f(x₁, x₂) e^{-i(x₁ w₁ + x₂ w₂)} dx₁ dx₂` across all regimes of
`-1/2 < α < 1`, `-1/2 < β < 1`, `α + β > 1/2`. -/
noncomputable def explicitFourier (t α β : ℝ) (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if 0 < α ∧ 0 < β then
    (rieszConst (α / 2)) ^ 2 * rieszConst β *
      ∫ u in Set.Ioo 0 t, ∫ v in Set.Ioo 0 t,
        |u - v| ^ (β - 1) * |u - w 0| ^ (α / 2 - 1) * |v - w 1| ^ (α / 2 - 1)
  else if 0 < α ∧ β = 0 then
    2 * Real.pi * (rieszConst (α / 2)) ^ 2 *
      ∫ u in Set.Ioo 0 t, |u - w 0| ^ (α / 2 - 1) * |u - w 1| ^ (α / 2 - 1)
  else if α = 0 ∧ 0 < β then
    (2 * Real.pi) ^ 2 * rieszConst β * boxRiesz t β (w 0) (w 1)
  else if 0 < α ∧ β < 0 then
    (rieszConst (α / 2)) ^ 2 * rieszConst β *
      ∫ ξ : ℝ, (psiKernel t α (w 0) (w 1) ξ - psiKernel t α (w 0) (w 1) 0) * |ξ| ^ (β - 1)
  else
    (rieszConst (α / 2)) ^ 2 * rieszConst β *
      ∫ u : ℝ, ∫ v : ℝ,
        (boxRiesz t β u v - boxRiesz t β (w 0) v - boxRiesz t β u (w 1) +
          boxRiesz t β (w 0) (w 1)) *
        |u - w 0| ^ (α / 2 - 1) * |v - w 1| ^ (α / 2 - 1)

theorem main :
    ∀ (t α β : ℝ), 0 < t →
      -1 / 2 < α → α < 1 → -1 / 2 < β → β < 1 → 1 / 2 < α + β →
      ∃ (hf : MemLp (targetFn t α β) 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))),
        (fun w : EuclideanSpace ℝ (Fin 2) =>
          ((Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin 2)) ℂ
            (hf.toLp (targetFn t α β)) : EuclideanSpace ℝ (Fin 2) → ℂ)
            ((2 * Real.pi)⁻¹ • w))) =ᵐ[volume]
        (fun w => (explicitFourier t α β w : ℂ)) := by
  sorry

end OMA.S_mo_194231
