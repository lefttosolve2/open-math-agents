import OMAStatements.S_mo_295866
open OMA.S_mo_295866
namespace OMAAux_S_mo_295866

theorem main_aux : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ), A.PosSemidef → B.PosSemidef →
    ((∃ U : Matrix.unitaryGroup (Fin n) ℝ, B = Unitary.conjStarAlgAut ℝ _ U A) ↔ A.charpoly = B.charpoly)  := by
  intro n A B hA hB
  constructor
  · rintro ⟨U, rfl⟩
    have e : Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) U A =
        (U : Matrix (Fin n) (Fin n) ℝ) * A * star (U : Matrix (Fin n) (Fin n) ℝ) := rfl
    rw [e, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul]
  · intro h
    have ha := hA.isHermitian
    have hb := hB.isHermitian
    have ev : ha.eigenvalues = hb.eigenvalues := (Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff ha hb).mpr h
    refine ⟨hb.eigenvectorUnitary * star ha.eigenvectorUnitary, ?_⟩
    have s1 := ha.spectral_theorem
    have s2 := hb.spectral_theorem
    rw [← ev] at s2
    have inv : Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) (star ha.eigenvectorUnitary) A =
        Matrix.diagonal (RCLike.ofReal ∘ ha.eigenvalues) := by
      conv_lhs => arg 2; rw [s1]
      rw [← Unitary.conjStarAlgAut_symm]
      exact StarAlgEquiv.symm_apply_apply _ _
    rw [map_mul]
    show B = Unitary.conjStarAlgAut ℝ _ hb.eigenvectorUnitary
      (Unitary.conjStarAlgAut ℝ _ (star ha.eigenvectorUnitary) A)
    rw [inv]
    exact s2
end OMAAux_S_mo_295866

theorem OMA.solution : type_of% @OMA.S_mo_295866.main := by exact @OMAAux_S_mo_295866.main_aux
