import Mathlib

/-!
# Rearrangement in Bessel function spaces

Source: https://mathoverflow.net/questions/208591
Credit: @SirMacke

For `0 < s < 1` and `f` in the Bessel potential space `L^{s,2}(ℝⁿ)`, does the symmetric-decreasing
rearrangement `f*` satisfy `‖(I - Δ)^{s/2} f*‖₂ ≤ ‖(I - Δ)^{s/2} f‖₂`?

Conventions.
* `ℝⁿ` is `EuclideanSpace ℝ (Fin n)` with Lebesgue measure, `n ≥ 1`; functions are complex valued
  (`f*` is the rearrangement of `|f|`, as usual).
* Mathlib's Fourier transform is `𝓕 g (ξ) = ∫ e^{-2πi⟪x, ξ⟫} g(x) dx`, unitary on `L²`; in this
  convention `(I - Δ)^{s/2}` is the Fourier multiplier `(1 + 4π²‖ξ‖²)^{s/2}`, so by Plancherel
  `‖(I - Δ)^{s/2} g‖₂² = ∫ (1 + 4π²‖ξ‖²)^s |𝓕 g (ξ)|² dξ`, which we use (valued in `ℝ≥0∞`).
* `L^{s,2}` is the set of `f ∈ L²` for which this quantity is finite. Since it is `ℝ≥0∞`-valued,
  the inequality is automatic when the right side is infinite, so we state it for all `f ∈ L²`;
  this is equivalent to the question (also under the source's literal weight `(1 + |ξ|)^{s/2}`,
  which is dominated by `(1 + |ξ|²)^{s/2}` up to a constant).
* For a measurable set `A`, `A*` is the open ball centred at `0` with the same measure;
  `f*(x) = ∫₀^∞ 1_{{|f| > t}*}(x) dt` (Lieb–Loss, *Analysis*, §3.3).
  We also assert that `f*` lies in `L²` (it is equimeasurable with `|f|`).
-/

namespace OMA.S_mo_208591

open MeasureTheory FourierTransform
open scoped ENNReal

/-- `ℝⁿ`. -/
abbrev Rn (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- The symmetric rearrangement `A*` of a set: the open ball centred at `0` whose radius is the
least `r ≥ 0` with `volume A ≤ volume (ball 0 r)`. -/
noncomputable def setStar {n : ℕ} (A : Set (Rn n)) : Set (Rn n) :=
  Metric.ball 0 (sInf {r : ℝ | 0 ≤ r ∧ volume A ≤ volume (Metric.ball (0 : Rn n) r)})

/-- The symmetric-decreasing rearrangement `f*(x) = ∫₀^∞ 1_{{|f| > t}*}(x) dt`. -/
noncomputable def symmDec {n : ℕ} (f : (Rn n) → ℂ) (x : Rn n) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ioi (0 : ℝ), Set.indicator (setStar {y | t < ‖f y‖}) (fun _ => (1 : ℝ≥0∞)) x

/-- `‖(I - Δ)^{s/2} g‖₂²`, computed on the Fourier side (Mathlib's convention). -/
noncomputable def besselEnergy {n : ℕ} (s : ℝ) (g : Lp ℂ 2 (volume : Measure (Rn n))) : ℝ≥0∞ :=
  ∫⁻ ξ, ENNReal.ofReal ((1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ s) *
    ‖((𝓕 g : Lp ℂ 2 (volume : Measure (Rn n))) : (Rn n) → ℂ) ξ‖ₑ ^ 2

theorem main :
    ∀ (n : ℕ), 0 < n → ∀ (s : ℝ), 0 < s → s < 1 →
      ∀ (f : (Rn n) → ℂ) (hf : MemLp f 2 volume),
        ∃ hstar : MemLp (fun x => ((symmDec f x).toReal : ℂ)) 2 volume,
          besselEnergy s hstar.toLp ≤ besselEnergy s hf.toLp := by
  sorry

end OMA.S_mo_208591
