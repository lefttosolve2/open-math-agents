import OMAStatements.S_mo_295866
import Mathlib

/-!
Conjugation by a unitary preserves the characteristic polynomial (charpoly_mul_comm).
Conversely, Hermitian matrices with equal characteristic polynomials have equal (sorted)
eigenvalue functions, so both are unitarily conjugate to the same diagonal matrix, and
U := U_B * star U_A conjugates A to B.
-/

theorem OMA.solution : type_of% @OMA.S_mo_295866.main := by
  intro n A B hApsd hBpsd
  have hA := hApsd.isHermitian
  have hB := hBpsd.isHermitian
  constructor
  · rintro ⟨U, rfl⟩
    rw [Unitary.conjStarAlgAut_apply, Matrix.charpoly_mul_comm, ← mul_assoc,
      Unitary.coe_star_mul_self, one_mul]
  · intro h
    have he := (hA.eigenvalues_eq_eigenvalues_iff hB).2 h
    refine ⟨hB.eigenvectorUnitary * star hA.eigenvectorUnitary, ?_⟩
    rw [Unitary.conjStarAlgAut_mul_apply, hA.conjStarAlgAut_star_eigenvectorUnitary, he]
    exact hB.spectral_theorem
