import Mathlib

/-!
# Under which conditions could a function analytic on a right half-plane be a unilateral Laplace transform of a function?

Source: https://mathoverflow.net/questions/275942
Credit: @bufoproover

What are necessary and sufficient conditions for a function holomorphic on a right
half-plane to be the unilateral Laplace transform of an ordinary function, whether
or not that function is square integrable? The source gives `1/√s` as motivation
for allowing functions outside `L²`.

For every real `a`, the given half-plane is `Re s > a`, and holomorphic means
complex differentiable there. A solution is a single complex-valued function `f`
on positive real time whose transform equals `F s` at every point of that same
half-plane. Values of `f` at nonpositive times are immaterial. For each `s`, the
integrand `exp(-s*t) * f(t)` must be Lebesgue integrable on each compact
subinterval of `(0, ∞)`. Its integral from `0` to `∞` is the sum of the two
independent improper limits obtained by splitting at `1`. This convention
allows conditional convergence and includes ordinary improper Riemann integrals
when those exist; it does not allow principal values or distributions.

The criterion uses the Fourier normalization with forward kernel
`exp(-2π i y t)`. For every real `c > a`, the function
`y ↦ F(c + 2π i y) / (c + 2π i y - a)` must be in `L²` for Lebesgue measure
on the real frequency axis. Its `L²` inverse Fourier transform must agree
almost everywhere with `exp(-(c-a)*t) * G(t)` for positive `t`, extended by
zero for `t ≤ 0`. The same `G` must work for all `c`; it must be absolutely
continuous on each compact subinterval of `(0, ∞)` and tend to zero as `t`
approaches zero from above. For each `c > a`, the indicated weighted
representative must also tend to zero at positive infinity.
-/

namespace OMA.S_mo_275942

open Filter MeasureTheory
open scoped Topology

def ImproperIntegralEq (k : ℝ → ℂ) (w : ℂ) : Prop :=
  (∀ u v : ℝ, 0 < u → u ≤ v → IntervalIntegrable k volume u v) ∧
    ∃ l r : ℂ,
      Tendsto (fun u : ℝ => ∫ t in u..(1 : ℝ), k t)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 l) ∧
      Tendsto (fun v : ℝ => ∫ t in (1 : ℝ)..v, k t) atTop (𝓝 r) ∧
      l + r = w

noncomputable def verticalQuotient (a c : ℝ) (F : ℂ → ℂ) (y : ℝ) : ℂ :=
  let z := Complex.mk c (2 * Real.pi * y)
  F z / (z - (a : ℂ))

noncomputable def dampedPrimitive (a c : ℝ) (G : ℝ → ℂ) (t : ℝ) : ℂ :=
  if 0 < t then Complex.ofReal (Real.exp (-(c - a) * t)) * G t else 0

theorem main :
    ∀ (a : ℝ) (F : ℂ → ℂ),
      DifferentiableOn ℂ F {s : ℂ | a < s.re} →
        ((∃ f : ℝ → ℂ, ∀ s : ℂ, a < s.re →
            ImproperIntegralEq (fun t : ℝ => Complex.exp (-s * (t : ℂ)) * f t) (F s)) ↔
          ∃ G : ℝ → ℂ,
            (∀ u v : ℝ, 0 < u → u ≤ v → AbsolutelyContinuousOnInterval G u v) ∧
            Tendsto G (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 0) ∧
            ∀ c : ℝ, a < c →
              Tendsto (dampedPrimitive a c G) atTop (𝓝 0) ∧
              ∃ h : MemLp (verticalQuotient a c F) 2 volume,
                dampedPrimitive a c G =ᵐ[volume]
                  ⇑((Lp.fourierTransformₗᵢ ℝ ℂ).symm (h.toLp (verticalQuotient a c F)))) := by
  sorry

end OMA.S_mo_275942
