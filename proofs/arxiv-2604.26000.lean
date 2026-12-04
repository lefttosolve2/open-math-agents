import OMAStatements.S_arxiv_2604_26000

-- Problem: arxiv-2604.26000
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_26000.main := by
  intro V _ _ p q slope _ start hs
  constructor
  · rintro ⟨len, fin, hl, hf, h⟩
    refine ⟨start / len, fin / len, div_pos hs hl, div_pos hf hl, ?_⟩
    have h2 : len • slope = fin • q - start • p := by
      rw [← h]
      abel
    have h3 : slope = len⁻¹ • (len • slope) := by
      rw [smul_smul, inv_mul_cancel₀ hl.ne', one_smul]
    rw [h3, h2, smul_sub, smul_smul, smul_smul, smul_neg, div_eq_inv_mul, div_eq_inv_mul]
    abel
  · rintro ⟨a, b, ha, hb, rfl⟩
    refine ⟨start / a, start / a * b, div_pos hs ha, mul_pos (div_pos hs ha) hb, ?_⟩
    rw [smul_add, smul_smul, smul_smul, smul_neg, div_mul_cancel₀ _ ha.ne']
    abel
