import Mathlib

/-!
# Harmonic-coordinate transition bounds on an overlap

Source: https://mathoverflow.net/questions/222966
Question by IvanG, CC BY-SA.
Credit: @treybeathard-jpg

Take dimension two and the case k=0, α=1/2. The underlying manifold
is the union of the unit disk and its image under chart, with the
ordinary Euclidean metric. One chart is the identity on the disk.
The other is the inverse of chart from its image to the disk; that
inverse is harmonic. The transition from the second coordinates to
the first is chart on the set of z in the disk with chart z in the disk.
The metric coefficients are δᵢⱼ in the first coordinates and
factor(z) δᵢⱼ in the second coordinates.

Both the metric and its inverse have bounded half-Hölder coefficients,
but the transition has unbounded second derivative on the full overlap.
Away from the point where these overlap points approach the boundary,
the stated distance-dependent derivative bound holds.
-/

open Set Filter Metric
open scoped Topology

namespace OMA.S_mo_222966

noncomputable section

def disk : Set ℂ := ball 0 1
def root (z : ℂ) : ℂ := z ^ (2⁻¹ : ℂ)
def chart (z : ℂ) : ℂ := z - (1 - z) * root (1 - z) / 8
def chartDeriv (z : ℂ) : ℂ := 1 + (3 / 16 : ℂ) * root (1 - z)
def factor (z : ℂ) : ℝ := ‖chartDeriv z‖ ^ 2

theorem main :
    (∃ e : OpenPartialHomeomorph ℂ ℂ,
      e.source = disk ∧ e.target = chart '' disk ∧ (e : ℂ → ℂ) = chart ∧
      AnalyticOnNhd ℂ e disk ∧
      InnerProductSpace.HarmonicOnNhd e.symm (chart '' disk)) ∧
    (∀ z ∈ disk, HasDerivAt chart (chartDeriv z) z ∧ 1/4 ≤ factor z ∧ factor z ≤ 2) ∧
    (∀ z ∈ disk, ∀ w ∈ disk,
      ‖chartDeriv z - chartDeriv w‖ ≤ (3/16) * Real.sqrt ‖z-w‖ ∧
      |factor z - factor w| ≤ Real.sqrt ‖z-w‖ ∧
      |(factor z)⁻¹ - (factor w)⁻¹| ≤ 16 * Real.sqrt ‖z-w‖) ∧
    (∀ δ : ℝ, 0 < δ → ∀ z ∈ disk, δ ≤ ‖1-z‖ →
      ‖deriv (deriv chart) z‖ ≤ (3/32 : ℝ) / Real.sqrt δ) ∧
    (∀ r : ℝ, 0 < r → r < 1/2 →
      let z : ℂ := ↑(1 - r^2 : ℝ)
      z ∈ disk ∧ chart z ∈ disk ∧ ‖deriv (deriv chart) z‖ = 3 / (32*r)) ∧
    ∀ B : ℝ, ∃ z ∈ disk, chart z ∈ disk ∧ B < ‖deriv (deriv chart) z‖ := by
  sorry

end
end OMA.S_mo_222966
