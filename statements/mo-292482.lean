import Mathlib

/-!
# The uncentered Gagliardo–Nirenberg inequality on annuli

MathOverflow 292482, Question 2.
https://mathoverflow.net/questions/292482

This states the proposed estimate with the function in place of its mean-zero
part. For scalar-valued functions the operator norm of the Fréchet derivative
equals the Euclidean norm of the gradient.
-/

open MeasureTheory
open scoped ENNReal

namespace OMA.S_mo_292482

def annulus (d : ℕ) (r R : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | r < ‖x‖ ∧ ‖x‖ < R}

theorem main :
    ∀ (d : ℕ) (r R τ p q a : ℝ), 1 ≤ d → 0 < r → r < R →
      0 < τ → 1 ≤ p → 1 ≤ q → a ∈ Set.Icc (0 : ℝ) 1 →
      1 / τ = a * (1 / p - 1 / (d : ℝ)) + (1 - a) / q →
      let D := annulus d r R
      let μ := volume.restrict D
      ∃ C : ℝ, 0 < C ∧
        ∀ u : EuclideanSpace ℝ (Fin d) → ℝ, ContDiffOn ℝ 1 u D →
          eLpNorm u (ENNReal.ofReal τ) μ ≤ ENNReal.ofReal C *
            eLpNorm (fun x ↦ ‖fderiv ℝ u x‖) (ENNReal.ofReal p) μ ^ a *
            eLpNorm u (ENNReal.ofReal q) μ ^ (1 - a) := by
  sorry

end OMA.S_mo_292482
