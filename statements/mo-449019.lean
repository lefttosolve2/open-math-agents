import Mathlib

open MeasureTheory

namespace OMA.S_mo_449019

abbrev Coordinates (d : ℕ) := Fin (d + 1) → ℝ

/-- The Minkowski metric in coordinates with time coordinate 0. -/
def metricMatrix (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.diagonal (fun i => if i = 0 then -1 else 1)

def IsSpecialLorentz (d : ℕ) (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) : Prop :=
  A.transpose * metricMatrix d * A = metricMatrix d ∧ A.det = 1

noncomputable def jacobian {d : ℕ} (f : Coordinates d → Coordinates d)
    (x : Coordinates d) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  fun i j => (fderiv ℝ f x) (Pi.single j 1) i

/-- Minkowski analogue of the rigidity question for Sobolev isometries.
The Sobolev map is represented by its locally Lipschitz representative on U.
The determinant condition expresses preservation of orientation.
Source: https://mathoverflow.net/questions/449019 -/
theorem main :
    ∀ (d : ℕ) (U : Set (Coordinates d)) (f : Coordinates d → Coordinates d),
      IsOpen U → IsConnected U → LocallyLipschitzOn U f →
      MemLp f ⊤ (volume.restrict U) →
      (∀ i j, MemLp (fun x => jacobian f x i j) ⊤ (volume.restrict U)) →
      (∀ᵐ x ∂(volume.restrict U), DifferentiableAt ℝ f x ∧
        IsSpecialLorentz d (jacobian f x)) →
      ∃ (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (b : Coordinates d),
        IsSpecialLorentz d A ∧ ∀ x ∈ U, f x = A.mulVec x + b := by
  sorry

end OMA.S_mo_449019
