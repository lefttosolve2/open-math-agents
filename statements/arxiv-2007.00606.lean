import Mathlib

/-!
# The rotating-translating helix solves binormal flow

Juan Dávila, Manuel del Pino, Monica Musso, and Juncheng Wei,
*Travelling helices and the vortex filament conjecture in the incompressible Euler equations*,
Section 1, the verification of the helix parametrization in the rescaled binormal equation.
https://arxiv.org/abs/2007.00606

The curve has radius R and pitch parameter h. Its time derivative equals
twice the circulation parameter times the cross product of its first and
second spatial derivatives, as required by the rescaled filament law.
-/

namespace OMA.S_arxiv_2007_00606

noncomputable def angle (R h c s τ : ℝ) : ℝ :=
  (s - (2 * c * h / (h ^ 2 + R ^ 2)) * τ) / √(h ^ 2 + R ^ 2)

noncomputable def helix (R h c s τ : ℝ) : Fin 3 → ℝ :=
  ![R * Real.cos (angle R h c s τ), R * Real.sin (angle R h c s τ),
    (h * s + (2 * c * R ^ 2 / (h ^ 2 + R ^ 2)) * τ) / √(h ^ 2 + R ^ 2)]

theorem main :
    ∀ R h c : ℝ, 0 < R → h ≠ 0 → ∀ s τ : ℝ,
      (fun i => deriv (fun t => helix R h c s t i) τ) =
        (2 * c) • crossProduct (fun i => deriv (fun u => helix R h c u τ i) s)
          (fun i => deriv (fun v => deriv (fun u => helix R h c u τ i) v) s) := by
  sorry

end OMA.S_arxiv_2007_00606
