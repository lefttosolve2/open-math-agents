import Mathlib

/-!
# Which irrational numbers have continued-fraction geometric means converging to Khinchin's constant?

Source: https://en.wikipedia.org/wiki/simple_continued_fraction
Credit: @mwhuss

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading decisions (see PLAN note):
- The source ("Typical continued fractions") states: for almost all numbers on the unit
  interval, Khinchin proved that the geometric mean of the continued fraction coefficients
  a_1, ..., a_n tends to Khinchin's constant K_0.
- "almost all numbers on the unit interval" is formalized as `MeasureTheory.Measure.ae`
  with Lebesgue measure restricted to the unit interval [0, 1].
- The coefficients a_i (i >= 1) of x are defined via the Gauss map, matching the source's
  recursive scheme: a_1 = floor(1/x), then iterate x |-> fract(1/x).
- K_0 is defined by the infinite product on the linked "Khinchin's constant" page:
  K_0 = prod_{r=1}^infty (1 + 1/(r(r+2)))^(log_2 r).
  (The source's decimal "2.6854520010..." is a known typo on that page; the product
  formula is the authoritative definition, value approx 2.685452053...)
-/

namespace OMA.S_wp_simple_continued_fraction

open Filter
open scoped Topology

noncomputable section

/-- One step of the Gauss map: `gaussFrac n x` is the fractional tail remaining after
the first `n` continued-fraction coefficients of `x` have been peeled off. -/
noncomputable def gaussFrac : ℕ → ℝ → ℝ
  | 0, x => Int.fract x
  | n + 1, x => Int.fract (gaussFrac n x)⁻¹

/-- The `(n+1)`-st simple continued fraction coefficient of `x` (the `a_{n+1}` of the
source, for `x` in the unit interval): `a_1 = floor(1/x)`, `a_2 = floor(1/fract(1/x))`, ... -/
noncomputable def cfCoeff (x : ℝ) (n : ℕ) : ℤ :=
  ⌊(gaussFrac n x)⁻¹⌋

/-- Khinchin's constant: `K₀ = ∏'ᵣ (1 + 1/(r(r+2))) ^ (log₂ r)`
(the `r = 0` factor equals `1`, so the product over all `r : ℕ` is the source's
product over `r ≥ 1`). -/
noncomputable def khinchinConstant : ℝ :=
  ∏' r : ℕ, (1 + 1 / ((r : ℝ) * (r + 2))) ^ (Real.logb 2 r)

/-- Khinchin's theorem (source statement): for Lebesgue-almost every `x` in the unit
interval, the geometric mean `(a₁ ⋯ aₙ)^(1/n)` of the first `n` simple continued
fraction coefficients of `x` converges to Khinchin's constant. -/
theorem main :
    ∀ᵐ x ∂(MeasureTheory.MeasureSpace.volume.restrict (Set.Icc (0 : ℝ) 1)),
      Filter.Tendsto
        (fun n : ℕ => (∏ k ∈ Finset.range n, (cfCoeff x k : ℝ)) ^ (1 / (n : ℝ)))
        Filter.atTop (𝓝 khinchinConstant) := by
  sorry

end
end OMA.S_wp_simple_continued_fraction
