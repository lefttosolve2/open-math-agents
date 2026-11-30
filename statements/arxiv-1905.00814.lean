import Mathlib

/-!
# The planar Jacobian as a difference of squared norms

Tuomas P. Hytönen, *Of commutators and Jacobians*, Section 3, planar Jacobian identity.
https://arxiv.org/abs/1905.00814

The real matrix is the Jacobian of the two real components at a point.
The complex numbers formed from its columns are the two coordinate derivatives of
their complex combination. Their Wirtinger combinations recover the determinant.
-/

namespace OMA.S_arxiv_1905_00814

def complexColumn (J : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2) : ℂ :=
  ⟨J 0 i, J 1 i⟩

theorem main : ∀ (J : Matrix (Fin 2) (Fin 2) ℝ),
    J.det =
      ‖(complexColumn J 0 - Complex.I * complexColumn J 1) / 2‖ ^ 2 -
      ‖(complexColumn J 0 + Complex.I * complexColumn J 1) / 2‖ ^ 2 := by
  sorry

end OMA.S_arxiv_1905_00814
