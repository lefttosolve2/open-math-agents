import OMAStatements.S_arxiv_2604_26000

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_26000.main := by
  intro V _ _ p q slope _ start hstart
  constructor
  · rintro ⟨length, finish, hlength, hfinish, hedge⟩
    refine ⟨start / length, finish / length, div_pos hstart hlength,
      div_pos hfinish hlength, ?_⟩
    have hscaled : length • slope = start • (-p) + finish • q := calc
      length • slope = -(start • p) + (start • p + length • slope) := by abel
      _ = _ := by rw [hedge, smul_neg]
    calc
      slope = length⁻¹ • (length • slope) := by
        rw [smul_smul, inv_mul_cancel₀ hlength.ne', one_smul]
      _ = (start / length) • (-p) + (finish / length) • q := by
        simp [hscaled, smul_add, smul_smul, div_eq_mul_inv, mul_comm]
  · rintro ⟨a, b, ha, hb, hslope⟩
    let length := start / a
    have hlength : 0 < length := div_pos hstart ha
    have hcancel : length * a = start := div_mul_cancel₀ start ha.ne'
    refine ⟨length, length * b, hlength, mul_pos hlength hb, ?_⟩
    rw [hslope, smul_add, smul_smul, smul_smul, hcancel, smul_neg]
    abel
