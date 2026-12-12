import Mathlib

/-!
# Biharmonic Brezis–Kato question without boundary conditions

Source: https://mathoverflow.net/questions/125135/
Credit: @treybeathard-jpg

A counterexample to the global implication. Dimension seven, coefficient zero,
and exponent eight suffice. The bounded open domain is convex. The witness is
smooth in the domain, so the classical partial derivatives through order two
are also its distributional derivatives. The statement checks their L²
membership as well as the biharmonic weak identity against test functions.
No boundary condition was prescribed. The same witness belongs to every
local Lᵖ. The general local theorem is a separate question.
-/

namespace OMA.S_mo_125135

open Set Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal

abbrev E := EuclideanSpace ℝ (Fin 7)
def Ω : Set E := {x | ‖x‖ < 1 ∧ ‖x‖ < 2 * x 0}
noncomputable def u (x : E) : ℝ := x 0 / ((x 0)^2 + (x 1)^2)
noncomputable def dx (i : Fin 7) (f : E → ℝ) (x : E) :=
  fderiv ℝ f x (EuclideanSpace.single i 1)
noncomputable def lap (f : E → ℝ) (x : E) : ℝ :=
  ∑ i : Fin 7, dx i (dx i f) x

/-- The global implication fails even for harmonic solutions. -/
theorem main :
    IsOpen Ω ∧ Ω.Nonempty ∧ Convex ℝ Ω ∧ Bornology.IsBounded Ω ∧
    ContDiffOn ℝ ∞ u Ω ∧
    MemLp u 2 (volume.restrict Ω) ∧
    (∀ i : Fin 7, MemLp (dx i u) 2 (volume.restrict Ω)) ∧
    (∀ i j : Fin 7, MemLp (dx j (dx i u)) 2 (volume.restrict Ω)) ∧
    (∀ x ∈ Ω, lap u x = 0) ∧
    (∃ a : E → ℝ, MemLp a (7/4 : ℝ≥0∞) (volume.restrict Ω) ∧
      ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        (∫ x in Ω, lap u x * lap φ x) = ∫ x in Ω, a x * u x * φ x) ∧
    (∀ K ⊆ Ω, IsCompact K → ∀ p : ℝ≥0∞, MemLp u p (volume.restrict K)) ∧
    ¬ MemLp u 8 (volume.restrict Ω) := by
  sorry

end OMA.S_mo_125135
