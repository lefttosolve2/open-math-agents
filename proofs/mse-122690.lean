import OMAStatements.S_mse_122690

theorem OMA.solution : type_of% @OMA.S_mse_122690.main := by
  intro L M P Q A B a1 a0 b1 b0 x answer
  constructor
  · intro h
    by_cases hL : L x <;> by_cases hM : M x
    · obtain ⟨u, hu1, hu2⟩ := (a1 x).mp hL
      obtain ⟨v, hv1, hv2⟩ := (b1 x).mp hM
      have hans : answer = false := by
        cases answer <;> simp_all
      refine ⟨u, v, true, true, hu1, hv1, ?_, ?_⟩
      · simp only [Polynomial.eval_add, Polynomial.eval_C]
        omega
      · simp [OMA.S_mse_122690.combine, hans, hu2, hv2]
    · obtain ⟨u, hu1, hu2⟩ := (a1 x).mp hL
      obtain ⟨v, hv1, hv2⟩ := (b0 x).mp hM
      have hans : answer = true := by
        cases answer <;> simp_all
      refine ⟨u, v, true, false, hu1, hv1, ?_, ?_⟩
      · simp only [Polynomial.eval_add, Polynomial.eval_C]
        omega
      · simp [OMA.S_mse_122690.combine, hans, hu2, hv2]
    · obtain ⟨u, hu1, hu2⟩ := (a0 x).mp hL
      obtain ⟨v, hv1, hv2⟩ := (b1 x).mp hM
      have hans : answer = true := by
        cases answer <;> simp_all
      refine ⟨u, v, false, true, hu1, hv1, ?_, ?_⟩
      · simp only [Polynomial.eval_add, Polynomial.eval_C]
        omega
      · simp [OMA.S_mse_122690.combine, hans, hu2, hv2]
    · obtain ⟨u, hu1, hu2⟩ := (a0 x).mp hL
      obtain ⟨v, hv1, hv2⟩ := (b0 x).mp hM
      have hans : answer = false := by
        cases answer <;> simp_all
      refine ⟨u, v, false, false, hu1, hv1, ?_, ?_⟩
      · simp only [Polynomial.eval_add, Polynomial.eval_C]
        omega
      · simp [OMA.S_mse_122690.combine, hans, hu2, hv2]
  · rintro ⟨u, v, a, b, hu1, hv1, _, hcomb⟩
    simp only [OMA.S_mse_122690.combine, Bool.and_eq_true, beq_iff_eq] at hcomb
    rcases hcomb with ⟨⟨hab, hA⟩, hB⟩
    cases a <;> cases b
    · have hL : ¬ L x := (a0 x).mpr ⟨u, hu1, hA⟩
      have hM : ¬ M x := (b0 x).mpr ⟨v, hv1, hB⟩
      have hans : answer = false := by simpa using hab.symm
      simp [hans, hL, hM]
    · have hL : ¬ L x := (a0 x).mpr ⟨u, hu1, hA⟩
      have hM : M x := (b1 x).mpr ⟨v, hv1, hB⟩
      have hans : answer = true := by simpa using hab.symm
      simp [hans, hL, hM]
    · have hL : L x := (a1 x).mpr ⟨u, hu1, hA⟩
      have hM : ¬ M x := (b0 x).mpr ⟨v, hv1, hB⟩
      have hans : answer = true := by simpa using hab.symm
      simp [hans, hL, hM]
    · have hL : L x := (a1 x).mpr ⟨u, hu1, hA⟩
      have hM : M x := (b1 x).mpr ⟨v, hv1, hB⟩
      have hans : answer = false := by simpa using hab.symm
      simp [hans, hL, hM]
