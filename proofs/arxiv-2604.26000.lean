import OMAStatements.S_arxiv_2604_26000
theorem OMA.solution : type_of% @OMA.S_arxiv_2604_26000.main := by
  intro V _ _ p q slope _ start hs
  constructor
  · rintro ⟨L, f, hL, hf, h⟩
    refine ⟨start / L, f / L, by positivity, by positivity, ?_⟩
    have hLs : L • slope = f • q - start • p := by rw [← h]; abel
    apply smul_right_injective V hL.ne'
    simp only
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hL.ne', mul_div_cancel₀ _ hL.ne', hLs,
      smul_neg]
    abel
  · rintro ⟨a, b, ha, hb, h⟩
    refine ⟨start / a, start * b / a, by positivity, by positivity, ?_⟩
    rw [h, smul_add, smul_smul, smul_smul, smul_neg, div_mul_cancel₀ start ha.ne',
      show start / a * b = start * b / a by ring]
    abel
