import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Time regularity of an integrated transport equation

Source: https://mathoverflow.net/questions/402305 (demlevi33, 2021).
Credit: @JoakimMunkhammar

The proposed implication is tested on the bounded Lipschitz unit square at T=1.
Consider solutions independent of the second coordinate, a spatially constant velocity
`(b(t),0)`, and zero forcing. For these functions, spatial integrals on the square
reduce to integrals on the unit interval. The test `v(x)` can be the integral in the
second coordinate of any H¹ test on the square; it suffices to allow every integrable
`v`. In this class a counterexample to the proposed implication suffices.

`w` and `q` are the actual spatial and time derivatives on the open time interval.
The local classical regularity below also identifies them as distributional derivatives.
The same one-dimensional identities also give a radial example on the smooth annulus
1 < r < 2: take x = r - 1 and vector velocity b(t) times the radial unit vector.
The Jacobian r lies between 1 and 2, and r times an angularly averaged test is again
integrable. The two space-time energy bounds and the integrable squared velocity are the source's
L²-in-time H¹ hypotheses. The zero forcing belongs to that space as well.
-/

open Set MeasureTheory

namespace OMA.S_mo_402305

def finiteEnergy (g : ℝ → ℝ → ℝ) : Prop :=
  IntervalIntegrable (fun t => ∫ x in (0:ℝ)..1, (g t x)^2) volume 0 1

def TransportSolution (u w q : ℝ → ℝ → ℝ) (b : ℝ → ℝ) : Prop :=
  (∀ g ∈ [u,w,q], Measurable (Function.uncurry g)) ∧
  (∀ g ∈ [u,w,q], ContinuousOn (Function.uncurry g) (Ico 0 1 ×ˢ Icc 0 1)) ∧
  (∀ t ∈ Ico (0:ℝ) 1, ∀ x ∈ Icc (0:ℝ) 1,
    HasDerivAt (u t) (w t x) x ∧ HasDerivAt (fun s => u s x) (q t x) t) ∧
  finiteEnergy u ∧ finiteEnergy w ∧
  Measurable b ∧ IntervalIntegrable (fun t => (b t)^2) volume 0 1 ∧
  (∀ t ∈ Ico (0:ℝ) 1, ∀ x ∈ Icc (0:ℝ) 1, q t x + b t * w t x = 0) ∧
  (∀ t ∈ Ico (0:ℝ) 1, ∀ v : ℝ → ℝ, IntervalIntegrable v volume 0 1 →
    (∫ x in (0:ℝ)..1, (u t x - u 0 x) * v x) =
      -(∫ s in (0:ℝ)..t, ∫ x in (0:ℝ)..1, (b s * w s x) * v x))

theorem main : ∀ (u w q : ℝ → ℝ → ℝ) (b : ℝ → ℝ),
    TransportSolution u w q b → finiteEnergy q := by
  sorry

end OMA.S_mo_402305
