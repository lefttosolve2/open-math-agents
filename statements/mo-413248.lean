import Mathlib

/-!
# Small eigenvalues for flat unitary bundles on a finite-area hyperbolic surface
Source: https://mathoverflow.net/questions/413248
Credit: @treybeathard-jpg

Use the real quadratic form 4 energy minus mass, restricted to an arbitrary
finite orthonormal family of m eigenfunctions (multiplicities included).
The data below are obtained by cutting the surface into k small core cells
and c cusps. Each cusp is cut along a seam and trivialized on the strip.
No control of the holonomy or of the distance of its spectrum from 1
is needed. The proof file explains the geometric construction.

In each of the n complex fiber coordinates record one average per core cell
and one horizontal mean at the base of each cusp. On each cusp use log
height t and remove the square root of the volume weight from the measure
by putting it into the mean. There are 2*c*n real mean functions g. The
finite-height contribution of a mean to the shifted form is channel below.
The other terms come from the compact cells and horizontal fluctuations.
-/
namespace OMA.S_mo_413248
open Filter Topology

noncomputable def channel (g : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, 4 * (deriv g t + g t / 2)^2 - g t ^ 2

abbrev Coeff (m : ℕ) := Fin m → ℂ

structure Cut (n k c m : ℕ) (ev : Fin m → ℝ) where
  data : Coeff m →ₗ[ℂ] Coeff ((k + c) * n)
  g : Coeff m → Fin (2*c*n) → ℝ → ℝ
  core : Coeff m → Fin k → ℝ
  fluct : Coeff m → Fin c → ℝ → ℝ
  smooth : ∀ v j, ContDiff ℝ 1 (g v j)
  traceZero : ∀ v, data v = 0 → ∀ j, g v j 0 = 0
  cellPoincare : ∀ v, data v = 0 → ∀ i, 0 ≤ core v i
  horizontal : ∀ v i T, 0 ≤ T → 0 ≤ fluct v i T
  decomposition : ∀ v, Tendsto (fun T =>
    (∑ i, core v i) + (∑ i, fluct v i T) + ∑ j, channel (g v j) T)
    atTop (𝓝 (∑ i, (4 * ev i - 1) * ‖v i‖ ^ 2))
theorem main :
    (∀ (g : ℝ → ℝ), ContDiff ℝ 1 g → g 0 = 0 →
      ∀ T : ℝ, 0 ≤ T → 2 * g T ^ 2 ≤ channel g T) ∧
    ∀ (n k c m : ℕ) (ev : Fin m → ℝ), (∀ i, ev i < 1 / 4) →
      ∀ D : Cut n k c m ev, Function.Injective D.data ∧ m ≤ (k + c) * n := by
  sorry
end OMA.S_mo_413248
