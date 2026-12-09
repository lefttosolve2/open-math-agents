import Mathlib

/-!
# Existence of unbounded $M \subset \Bbb{R}$ of finite measure s.t. $1_M$ is $L^p$-Fourier multiplier

Source: https://mathoverflow.net/questions/298470
Credit: @SirMacke

Is there a measurable set `M ⊆ ℝ` such that
1. `0 < λ(M) < ∞`;
2. `λ(M \ [-r, r]) > 0` for all `r > 0`;
3. `1_M` is an `L^p`-Fourier multiplier for some `p ≠ 2`, i.e. `f ↦ 𝓕⁻¹(𝓕 f · 1_M)` extends from
   `L²` to a bounded operator on `L^p(ℝ)`;
4. `𝓕⁻¹ 1_M ∈ ⋂_{1 < q < ∞} L^q(ℝ)`?
We state the question as the existence claim.

Formalization choices:
* `L^p` here means `1 ≤ p < ∞` (for `p = ∞` the operator defined on `L² ∩ L^∞` does not determine
  an extension, and the standard notion of `L^p` multiplier uses `p < ∞`).
* Condition 3 is stated on Schwartz functions, the standard equivalent form: they are dense in
  `L²`, in `L^p` and in `L² ∩ L^p`, and for them `𝓕 f · 1_M` is integrable, so the `L²` operator
  is given by the inverse Fourier integral. Boundedness `‖T f‖_p ≤ C ‖f‖_p` on Schwartz functions
  is equivalent to the existence of the bounded extension.
* Since `λ(M) < ∞`, `1_M` is integrable and `𝓕⁻¹ 1_M` is the inverse Fourier integral.
* Mathlib's normalization `𝓕 f (ξ) = ∫ e^{-2πi x ξ} f x dx` is used; changing the normalization
  rescales `M`, which preserves all four conditions.
-/

namespace OMA.S_mo_298470

open MeasureTheory FourierTransform

theorem main : ∃ M : Set ℝ, MeasurableSet M ∧
    (0 < volume M ∧ volume M < ⊤) ∧
    (∀ r : ℝ, 0 < r → 0 < volume (M \ Set.Icc (-r) r)) ∧
    (∃ p : ENNReal, 1 ≤ p ∧ p < ⊤ ∧ p ≠ 2 ∧ ∃ C : ENNReal, C < ⊤ ∧
      ∀ f : SchwartzMap ℝ ℂ,
        eLpNorm (𝓕⁻ (M.indicator (𝓕 (f : ℝ → ℂ)))) p volume ≤ C * eLpNorm (f : ℝ → ℂ) p volume) ∧
    (∀ q : ENNReal, 1 < q → q < ⊤ →
      MemLp (𝓕⁻ (M.indicator (fun _ => (1 : ℂ)))) q volume) := by
  sorry

end OMA.S_mo_298470
