import OMAStatements.S_mo_328600

/-!
# Generically full-rank linear matrix equation example (proof of OMA.S_mo_328600.main)
-/

namespace OMA.Proof_mo_328600

lemma main_proof : type_of% @OMA.S_mo_328600.main := by
  intro x y z
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.det_fin_two]
    simp [sq]
  · intro hx
    rw [Matrix.det_fin_two]
    simp [hx]
  · simp only [mul_eq_zero]
    tauto

end OMA.Proof_mo_328600

theorem OMA.solution : type_of% @OMA.S_mo_328600.main :=
  OMA.Proof_mo_328600.main_proof
