import Mathlib

/-!
# Boundedness of the Hilbert transform from Lᵖ to L^q for p, q ∈ (0, 1)

Source: https://mathoverflow.net/questions/262378

The question defines the Hilbert transform `ℋ` on `ℝ` via the Fourier multiplier by `sign ξ`
and equivalently as the Cauchy principal value singular integral
`(ℋ u)(x) = lim_{ε → 0⁺} ∫_{|x - y| > ε} u(y) / (i π (x - y)) dy`,
and asks whether there exist `p, q ∈ (0, 1)` for which `ℋ` is bounded from `Lᵖ(ℝ)` to `L^q(ℝ)`.

Formalization notes:
* We define `hilbertTransform u x` using the singular integral principal value formula from the
  question.
* `main` states the affirmative answer: there exist `p, q ∈ (0, 1)` and `C ≥ 0` such that
  `‖ℋ u‖_{L^q} ≤ C ‖u‖_{L^p}` for every smooth compactly supported function `u : ℝ → ℂ`.
  (Since `C_c^∞(ℝ)` sits inside every `L^p(ℝ)` and `ℋ` is defined everywhere on it, any bounded
  extension from `L^p` to `L^q` would in particular satisfy this bound on `C_c^∞(ℝ)`.)
-/

namespace OMA.S_mo_262378

open MeasureTheory Filter Topology
open scoped ContDiff

/-- The Hilbert transform defined as the Cauchy principal value singular integral. -/
noncomputable def hilbertTransform (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  Filter.limUnder (𝓝[>] (0 : ℝ)) fun ε =>
    ∫ y in {y : ℝ | ε < |x - y|}, u y / (Complex.I * Real.pi * ((x - y : ℝ) : ℂ))

/-- Affirmative answer to MathOverflow 262378: there exist `p, q ∈ (0, 1)` for which the Hilbert
transform satisfies an `Lᵖ(ℝ) → L^q(ℝ)` bound on smooth compactly supported functions. -/
theorem main :
    ∃ p q : ℝ, 0 < p ∧ p < 1 ∧ 0 < q ∧ q < 1 ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : ℝ → ℂ, ContDiff ℝ ∞ u → HasCompactSupport u →
        eLpNorm (hilbertTransform u) (ENNReal.ofReal q) volume ≤
          ENNReal.ofReal C * eLpNorm u (ENNReal.ofReal p) volume := by
  sorry

end OMA.S_mo_262378
