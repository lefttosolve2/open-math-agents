import Mathlib

/-!
# Bounding an expectation involving i.i.d. standard Gaussians and Rademacher

Source: https://mathoverflow.net/questions/353354
Credit: @tcmartin

For `γ ∈ (0, 1]`, `X = (X⁽¹⁾, …, X⁽ⁿ⁾)` i.i.d. standard Gaussian vectors in `ℝ^d`, and `Z`
uniform on `{-1, 1}^d` and independent of `X`, the source defines

  `φ(γ, d, n) = -1 + exp (n γ² d / 2) ·
      E_X [ (E_Z [∏ⱼ (1 + γ ⟨X⁽ʲ⁾, Z⟩)])² / ∏ᵢ cosh (γ ∑ⱼ X⁽ʲ⁾ᵢ) ]`

(the square is of the inner expectation over `Z`, as the asker confirms in the comments).

Conjecture (source): assuming `γ² d ≤ 1`, as long as `n γ⁴ d ≪ 1` we have `φ(γ, d, n) ≪ 1`,
in the regime `d ≫ 1`.

Reading of the asymptotic notation: the source uses `≪` informally. We take the standard
quantitative reading: for every `ε > 0` there are `δ > 0` and a threshold `D` such that
`φ(γ, d, n) ≤ ε` whenever `d ≥ D`, `0 < γ ≤ 1`, `γ² d ≤ 1`, `n ≥ 1` and `n γ⁴ d ≤ δ`.
The threshold `D` encodes the standing assumption `d ≫ 1`.

Modelling choices:
* `X` is a function `Fin n → Fin d → ℝ` under the product of standard real Gaussians, so its
  `n · d` coordinates are i.i.d. `N(0, 1)`, as in the source.
* `E_Z` is the exact average over the `2^d` sign vectors `{-1, 1}^d`, encoded as `Fin d → Bool`.
* The integrand is integrable (its numerator is a polynomial in `X` and its denominator is
  at least `1`), so the Bochner integral is the expectation of the source.
-/

namespace OMA.S_mo_353354

open MeasureTheory ProbabilityTheory

/-- The sign `±1` attached to a Boolean. -/
noncomputable def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- The law of `X = (X⁽¹⁾, …, X⁽ⁿ⁾)`: all `n · d` coordinates i.i.d. standard Gaussian. -/
noncomputable def lawX (d n : ℕ) : Measure (Fin n → Fin d → ℝ) :=
  Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin d => gaussianReal 0 1

/-- `E_Z [∏ⱼ (1 + γ ⟨X⁽ʲ⁾, Z⟩)]` for `Z` uniform on `{-1, 1}^d`. -/
noncomputable def innerExp (γ : ℝ) (d n : ℕ) (X : Fin n → Fin d → ℝ) : ℝ :=
  ((2 : ℝ) ^ d)⁻¹ *
    ∑ z : Fin d → Bool, ∏ j : Fin n, (1 + γ * ∑ i : Fin d, X j i * sgn (z i))

/-- The integrand of `E_X` in the definition of `φ`. -/
noncomputable def integrand (γ : ℝ) (d n : ℕ) (X : Fin n → Fin d → ℝ) : ℝ :=
  innerExp γ d n X ^ 2 / ∏ i : Fin d, Real.cosh (γ * ∑ j : Fin n, X j i)

/-- `φ(γ, d, n)` from the source. -/
noncomputable def phi (γ : ℝ) (d n : ℕ) : ℝ :=
  -1 + Real.exp (n * γ ^ 2 * d / 2) * ∫ X, integrand γ d n X ∂(lawX d n)

theorem main :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ D : ℕ,
      ∀ (γ : ℝ) (d n : ℕ), D ≤ d → 1 ≤ n → 0 < γ → γ ≤ 1 →
        γ ^ 2 * d ≤ 1 → n * γ ^ 4 * d ≤ δ → phi γ d n ≤ ε := by
  sorry

end OMA.S_mo_353354
