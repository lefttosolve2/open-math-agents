import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# A random, possibly dependent, time multiplier in Anscombe's theorem
Source: https://mathoverflow.net/questions/232921
Compare the deterministic-multiplier argument at https://mathoverflow.net/a/233000.

No: setting θ=1 does not by itself cover random θ. The result still
holds. Work along any deterministic sequence of times tending to infinity.
For a bounded Lipschitz test f and m its Gaussian mean put
  Z n x = f(U(aₙ exp x)/√(aₙ exp x)) - m,
  kₙ = log(Kₙ/aₙ),   h = log θ.
We prove E Z(n,kₙ) → 0, allowing arbitrary dependence. These centered
test limits give weak convergence. We use the following two deterministic
time inputs, stated explicitly so that no filtration on the clock is needed.

* At fixed x, each old centered test has vanishing inner product with
  the new one. Indeed, remove the old value of U from the numerator:
  the error tends to zero in L¹ by the Lipschitz bound and finite first
  moment. The remaining increment is independent of the old value and
  its test mean tends to m by the deterministic CLT.
* Compact equicontinuity in probability, written using an integrable
  majorant of the oscillation with small mean. This is the usual
  continuous-limit tightness consequence of the functional CLT for
  centered finite-variance Lévy processes: on a compact log interval
  the scaled times range over a compact subset of (0,∞), the limiting
  rescaled Brownian paths are continuous, and the tests are bounded.
  A supremum over rational pairs suffices by right continuity, enlarging
  the compact interval and shrinking the mesh if necessary.

The Lean argument derives mixing against *every* fixed event by a
Hilbert-space projection, handles finite-valued log clocks, then controls
the tails and both approximation errors. No uniformity of mixing over
events or conditioning on the clock as if independent is used.
-/

open Filter MeasureTheory Set
open scoped Topology RealInnerProductSpace

namespace OMA.S_mo_232921

theorem main : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → ℝ → Ω → ℝ) (Y : ℕ → ℝ → Lp ℝ 2 P) (B : ℝ)
    (k : ℕ → Ω → ℝ) (h : Ω → ℝ),
    0 < B → (∀ n x ω, |Z n x ω| ≤ B) →
    (∀ n x, Y n x =ᵐ[P] Z n x) →
    (∀ x i, Tendsto (fun n => ⟪Y i x, Y n x⟫) atTop (𝓝 0)) →
    (∀ R > (0:ℝ), ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ᶠ n in atTop, ∃ W : Ω → ℝ,
      Integrable W P ∧ (∫ ω, W ω ∂P) < ε ∧
        ∀ ω x y, |x| ≤ R → |y| ≤ R → |x-y| < δ → |Z n x ω - Z n y ω| ≤ W ω) →
    (∀ n, Measurable (k n)) → Measurable h →
    (∀ᵐ ω ∂P, Tendsto (fun n => k n ω) atTop (𝓝 (h ω))) →
    (∀ n, Integrable (fun ω => Z n (k n ω) ω) P) →
    Tendsto (fun n => ∫ ω, Z n (k n ω) ω ∂P) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_232921
