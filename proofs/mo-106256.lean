import OMAStatements.S_mo_106256
import Mathlib

def OMA.unipotentG : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two_of]⟩

theorem OMA.solution : type_of% @OMA.S_mo_106256.main := by
  refine ⟨?_, ?_⟩
  · intro h
    have hsub : OMA.S_mo_106256.orbit !![0, 0; 1, 0] ⊆
        {N : Matrix (Fin 2) (Fin 2) ℂ | N.det = 0} := by
      rintro N ⟨g, rfl⟩
      simp [Matrix.det_mul, Matrix.det_fin_two_of]
    have hclosed : IsClosed {N : Matrix (Fin 2) (Fin 2) ℂ | N.det = 0} :=
      isClosed_eq (continuous_id.matrix_det) continuous_const
    have hsub' := closure_minimal hsub hclosed
    have hH : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) ∈ OMA.S_mo_106256.sl2 := by
      simp [OMA.S_mo_106256.sl2, Matrix.trace_fin_two_of]
    rw [← h] at hH
    have hdet := hsub' hH
    simp [Matrix.det_fin_two_of] at hdet
  · intro h
    have hN : ((OMA.unipotentG : Matrix (Fin 2) (Fin 2) ℂ) * !![1, 0; 0, -1] *
        ((OMA.unipotentG⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)) ∈
        OMA.S_mo_106256.orbit !![1, 0; 0, -1] := ⟨OMA.unipotentG, rfl⟩
    rw [h] at hN
    obtain ⟨c, hc⟩ := hN
    rw [Matrix.SpecialLinearGroup.coe_inv] at hc
    have h01 := congrFun (congrFun hc 0) 1
    simp [OMA.unipotentG, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two_of] at h01
