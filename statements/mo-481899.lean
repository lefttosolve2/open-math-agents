import Mathlib

/-! # Representation of Dirac-delta distribution in subspace of functions
https://mathoverflow.net/questions/481899

No uniform linear dimension bound exists, even on the fixed interval [0,1],
at the fixed point 1, for one translated positive-part generator. Positivity
of its squared integral is precisely independence in L² for one generator.
-/
namespace OMA.S_mo_481899
open MeasureTheory Set

theorem main : ∀ C : ℝ, 0 < C → ∃ (a : ℝ) (φ w : ℝ → ℝ),
    0 < a ∧ a < 1 ∧ (∀ x, φ x = max (x - a) 0) ∧ Continuous φ ∧
    (∀ x, 0 ≤ φ x) ∧ MemLp φ 2 (volume.restrict (Icc 0 1)) ∧
    (0 < ∫ x in Icc (0 : ℝ) 1, (φ x)^2) ∧
    w ∈ Submodule.span ℝ ({φ} : Set (ℝ → ℝ)) ∧
    (∫ x in Icc (0 : ℝ) 1, φ x * w x) = φ 1 ∧
    C < ∫ x in Icc (0 : ℝ) 1, (w x)^2 := by sorry
end OMA.S_mo_481899
