import OMAStatements.S_mo_25052
import Mathlib

/-!
# Proof of mo-25052: Carathéodory's theorem

Directly applies Mathlib's `convexHull_eq_union`.
-/

namespace OMA.P_mo_25052

theorem main_proof : ∀ (n : ℕ) (s : Set (EuclideanSpace ℝ (Fin n))),
    convexHull ℝ s = ⋃ (t : Finset (EuclideanSpace ℝ (Fin n))) (_ : ↑t ⊆ s)
      (_ : AffineIndependent ℝ ((↑) : t → EuclideanSpace ℝ (Fin n))), convexHull ℝ ↑t :=
  fun _ _ => convexHull_eq_union

end OMA.P_mo_25052

theorem OMA.solution : type_of% @OMA.S_mo_25052.main := OMA.P_mo_25052.main_proof
