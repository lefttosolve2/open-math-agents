import Mathlib

/-!
# Is the Hausdorff dimension of the Apollonian gasket irrational?

Source: https://mathoverflow.net/questions/509304
Credit: @nlhoahiep

Question, as the source states it: "The Hausdorff dimension of the Apollonian gasket has been
computed to 128 digits (by Vytnova and Wormell). The first few digits are $1.3056867\ldots$.
Is it known whether this number is irrational?"

Conventions (standard readings, none stated otherwise in the source):
* The Euclidean plane is modeled as `ℂ` with its standard Euclidean metric (`dist z w = ‖z - w‖`),
  which is isometric to `ℝ²` and carries Mathlib's Hausdorff dimension `dimH : Set ℂ → ℝ≥0∞`.
* All Apollonian gaskets are Möbius-equivalent and hence have the same Hausdorff dimension
  (Möbius maps are locally bi-Lipschitz away from their pole, and a singleton has Hausdorff
  dimension `0`). We take the standard bounded integer Apollonian gasket inside the unit disk,
  generated from the root quadruple of mutually tangent circles with signed curvatures
  `(-1, 2, 2, 3)` and centers `(0, -1/2, 1/2, (2/3)i)`.
* Circles are represented in complex Descartes coordinates `(k, w) : ℤ × ℂ`, where `k` is the
  signed curvature (bend) and `w = k * c` is the curvature-weighted center. In these coordinates
  the four Apollonian inversions act linearly by
  `(kᵢ, wᵢ) ↦ (2 ∑_{l ≠ i} kₗ - kᵢ, 2 ∑_{l ≠ i} wₗ - wᵢ)`.
  The residue classes `(k₀, k₁, k₂, k₃) ≡ (3, 2, 2, 3) (mod 4)` are invariant under every
  reflection, so `k ≠ 0` throughout the entire orbit and `circleOf` never divides by zero.
* The Apollonian gasket `apollonianGasket : Set ℂ` is defined as the topological closure of the
  union of all circles (`Metric.sphere`) in the Apollonian orbit of `rootQuadruple`. This
  coincides with the residual set obtained by removing all open inner disks from the closed unit
  disk.
* Since `ℂ` has real dimension `2`, `dimH apollonianGasket < ⊤` (`Real.dimH_lt_top`), so
  `(dimH apollonianGasket).toReal : ℝ` is the exact real Hausdorff dimension without truncation,
  and irrationality is Mathlib's `Irrational`.

`main` states the positive answer.
-/

namespace OMA.S_mo_509304

noncomputable section

/-- The standard root quadruple of the bounded Apollonian circle packing inside the unit disk,
in complex Descartes coordinates `(k, w)` where `k : ℤ` is the signed curvature (bend) and
`w = k * c : ℂ` is the curvature-weighted center: curvatures `(-1, 2, 2, 3)` and centers
`(0, -1/2, 1/2, (2/3)i)`. -/
def rootQuadruple : Fin 4 → ℤ × ℂ
  | 0 => (-1, 0)
  | 1 => (2, -1)
  | 2 => (2, 1)
  | 3 => (3, 2 * Complex.I)

/-- Apply the `i`-th Apollonian reflection to a Descartes quadruple, leaving circles `j ≠ i`
fixed and replacing `(kᵢ, wᵢ)` by `(2 ∑_{l ≠ i} kₗ - kᵢ, 2 ∑_{l ≠ i} wₗ - wᵢ)`. -/
def reflectQuadruple (q : Fin 4 → ℤ × ℂ) (i : Fin 4) : Fin 4 → ℤ × ℂ :=
  fun j =>
    if j = i then
      (2 * (∑ l ≠ i, (q l).1) - (q i).1,
       2 * (∑ l ≠ i, (q l).2) - (q i).2)
    else
      q j

/-- The Descartes quadruple obtained from `rootQuadruple` by applying a finite sequence of
Apollonian reflections. -/
def orbitQuadruple (word : List (Fin 4)) : Fin 4 → ℤ × ℂ :=
  word.foldl reflectQuadruple rootQuadruple

/-- The Euclidean circle in `ℂ` given by complex Descartes coordinates `(k, w)`:
center `w / k` and radius `1 / |k|`. -/
def circleOf (c : ℤ × ℂ) : Set ℂ :=
  Metric.sphere (c.2 / (c.1 : ℂ)) (1 / |(c.1 : ℝ)|)

/-- The standard bounded Apollonian gasket in `ℂ`: the closure of the union of all circles in
the Apollonian orbit of `rootQuadruple`. -/
def apollonianGasket : Set ℂ :=
  closure (⋃ (word : List (Fin 4)) (i : Fin 4), circleOf (orbitQuadruple word i))

end

theorem main : Irrational (dimH apollonianGasket).toReal := by
  sorry

end OMA.S_mo_509304
