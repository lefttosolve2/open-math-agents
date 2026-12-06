import Mathlib

/-!
# Global smoothness from smooth minors of a weak Jacobian

Source: https://mathoverflow.net/questions/301559 (MathOverflow question 301559)
See also Shachar, Section 6.1: https://arxiv.org/abs/1805.07125
Credit: @deepqntm
-/

namespace OMA.S_mo_301559

open MeasureTheory Set
open scoped ContDiff ENNReal

abbrev Euclidean (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Distributional integration by parts for the coordinate weak derivatives.
Rows of `D` index output coordinates and columns index input coordinates. -/
def HasWeakJacobian {d : ℕ} (Ω : Set (Euclidean d)) (f : Euclidean d → Euclidean d)
    (D : Euclidean d → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ (i j : Fin d) (φ : Euclidean d → ℝ),
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    (∫ x in Ω, f x i * fderiv ℝ φ x (PiLp.single 2 j (1 : ℝ))) =
      -(∫ x in Ω, D x i j * φ x)

/-- A signed minor with rows and columns in increasing order. -/
noncomputable def minor {d k : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (I J : Fin k ↪o Fin d) : ℝ :=
  (M.submatrix I J).det

/-- If the weak Jacobian is orientation preserving almost everywhere and its
degree-`k` minors have smooth representatives, does the Sobolev map have a
smooth representative on the entire open set? -/
theorem main :
    ∀ (d k : ℕ), 3 ≤ d → 2 ≤ k → k < d → (Odd k ∨ Odd d) →
      ∀ (Ω : Set (Euclidean d)), IsOpen Ω →
      ∀ (p : ℝ≥0∞), 1 ≤ p →
      ∀ (f : Euclidean d → Euclidean d) (D : Euclidean d → Matrix (Fin d) (Fin d) ℝ),
      MemLp f p (volume.restrict Ω) →
      (∀ i j, MemLp (fun x => D x i j) p (volume.restrict Ω)) →
      HasWeakJacobian Ω f D →
      (∀ᵐ x ∂(volume.restrict Ω), 0 < (D x).det) →
      (∀ I J : Fin k ↪o Fin d, ∃ g : Euclidean d → ℝ,
        ContDiffOn ℝ ∞ g Ω ∧ (fun x => minor (D x) I J) =ᵐ[volume.restrict Ω] g) →
      ∃ F : Euclidean d → Euclidean d,
        ContDiffOn ℝ ∞ F Ω ∧ f =ᵐ[volume.restrict Ω] F := by
  sorry

end OMA.S_mo_301559
