import OMAStatements.S_mo_190710
open OMA.S_mo_190710
namespace OMAAux_S_mo_190710

theorem main_aux :
    (∀ {R : Type*} [CommRing R] (A J K B : Ideal R),
      A ≤ J → J * K ≤ B →
      A ⊔ J * K ≤ J ∧ J ≤ B.colon (K : Set R)) ∧
    (∀ {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R),
      let D := Ideal.span ({M.det} : Set R)
      ∀ r : R, (r ∈ D → ∃ C : Matrix (Fin n) (Fin n) R, M * C = r • 1) ∧
        ((∃ C : Matrix (Fin n) (Fin n) R, M * C = r • 1) → r ^ n ∈ D))  := by
  constructor
  · intro R _ A J K B hA hB
    refine ⟨sup_le hA Ideal.mul_le_left, fun x hx => ?_⟩
    rw [Submodule.mem_colon]
    intro p hp
    exact hB (Ideal.mul_mem_mul hx hp)
  · intro R _ n M D r
    constructor
    · intro hr
      obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hr
      refine ⟨s • M.adjugate, ?_⟩
      rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hs]
    · rintro ⟨C, hC⟩
      have h := congrArg Matrix.det hC
      rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at h
      exact h ▸ Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
end OMAAux_S_mo_190710

theorem OMA.solution : type_of% @OMA.S_mo_190710.main := by exact @OMAAux_S_mo_190710.main_aux
