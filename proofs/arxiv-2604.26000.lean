import OMAStatements.S_arxiv_2604_26000

namespace OMA.P_arxiv_2604_26000

open OMA.S_arxiv_2604_26000

theorem solution : type_of% @OMA.S_arxiv_2604_26000.main := by
  intro V _ _ p q slope _ start hstart
  constructor
  · rintro ⟨length, finish, hlen, hfin, heq⟩
    refine ⟨start / length, finish / length, div_pos hstart hlen, div_pos hfin hlen, ?_⟩
    have h1 : length • slope = start • (-p) + finish • q := by
      have h2 : length • slope = finish • q - start • p := eq_sub_of_add_eq' heq
      rw [h2, smul_neg, sub_eq_add_neg, add_comm]
    have hinv := congrArg (fun v : V => length⁻¹ • v) h1
    simp only [smul_smul, smul_add, inv_mul_cancel₀ hlen.ne', one_smul] at hinv
    rw [hinv, div_eq_inv_mul, div_eq_inv_mul]
  · rintro ⟨a, b, ha, hb, rfl⟩
    refine ⟨start / a, (start / a) * b, div_pos hstart ha, mul_pos (div_pos hstart ha) hb, ?_⟩
    rw [smul_add, smul_smul, smul_smul, smul_neg, div_mul_cancel₀ start ha.ne',
      add_neg_cancel_left]

end OMA.P_arxiv_2604_26000

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_26000.main :=
  OMA.P_arxiv_2604_26000.solution
