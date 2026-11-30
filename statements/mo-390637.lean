import Mathlib

/-!
# Generalization of Bernstein's inequality

Source: https://mathoverflow.net/questions/390637
-- Credit: @max-otc

Claim (as asked): for `f` in the Schwartz space `S(ℝ^d)` and a measurable set `E` with
`supp(f̂) ⊂ E ⊂ ℝ^d`, for every `1 ≤ p ≤ q ≤ ∞`,
`‖f‖_{L^q} ≤ |E|^(1/p - 1/q) ‖f‖_{L^p}`,
where `|E|` is the Lebesgue measure of `E`.

The answer shows this fails for `p > 2` (the case `q = ∞`), so the claim is stated here
for all `1 ≤ p ≤ q ≤ ∞`, as in the question.

Conventions: `ℝ^d` is `EuclideanSpace ℝ (Fin d)` with Lebesgue measure `volume`. `f` is complex-valued.
`𝓕` is Mathlib's Fourier transform (kernel `e^{-2πi x·ξ}`). `supp` is `tsupport`, the closure
of the nonvanishing set. Norms are `MeasureTheory.eLpNorm` valued in `ℝ≥0∞`, and
`p, q : ℝ≥0∞` range over `[1, ∞]`. The exponent is `1/p.toReal - 1/q.toReal`, with `1/∞`
read as `0` (as `ENNReal.toReal ∞ = 0` and `1/0 = 0` in Lean), so `q = ∞` gives
exponent `1/p`.
-/

open scoped FourierTransform

namespace OMA.S_mo_390637

theorem main : ∀ (d : ℕ) (f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (E : Set (EuclideanSpace ℝ (Fin d))),
    MeasurableSet E → tsupport (𝓕 (⇑f)) ⊆ E →
    ∀ p q : ENNReal, 1 ≤ p → p ≤ q →
      MeasureTheory.eLpNorm (⇑f) q MeasureTheory.volume ≤
        MeasureTheory.volume E ^ (1 / p.toReal - 1 / q.toReal) *
          MeasureTheory.eLpNorm (⇑f) p MeasureTheory.volume := by
  sorry

end OMA.S_mo_390637
