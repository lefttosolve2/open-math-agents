import Mathlib

namespace OMA.S_mo_55995

/-!
MathOverflow 55995: Finite subgroup of GL_2(C)
https://mathoverflow.net/questions/55995

Let `G` be a finite subgroup of `GL₂(ℂ)` (given by `[Fintype G]`).
We prove two fundamental structural properties of finite subgroups of `GL₂(ℂ)`:
1. Every `g ∈ G` has determinant a root of unity of order dividing `|G|`
   (`g.1.1.det ^ Fintype.card G = 1`) and hence unit modulus (`‖g.1.1.det‖ = 1`).
2. Weyl's unitary trick: there exists a `2 × 2` complex Hermitian matrix `H` which is
   strictly positive definite (`∀ v ≠ 0, 0 < (star v ⬝ᵥ H.mulVec v).re`) and
   `G`-invariant (`∀ h : G, h.1.1.conjTranspose * H * h.1.1 = H`).
-/

theorem main (G : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℂ)) [Fintype G] :
    (∀ g : G, g.1.1.det ^ Fintype.card G = 1 ∧ ‖g.1.1.det‖ = 1) ∧
    (∃ H : Matrix (Fin 2) (Fin 2) ℂ,
      H.IsHermitian ∧
      (∀ v : Fin 2 → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ H.mulVec v).re) ∧
      (∀ h : G, h.1.1.conjTranspose * H * h.1.1 = H)) := by
  sorry

end OMA.S_mo_55995
