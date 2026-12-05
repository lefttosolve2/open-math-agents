import OMAStatements.S_arxiv_2604_26000
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_26000.main := by
  intro V _ _ p q slope _ start hstart
  constructor
  · rintro ⟨length, finish, hlen, hfin, h⟩
    refine ⟨start / length, finish / length, div_pos hstart hlen, div_pos hfin hlen, ?_⟩
    have h1 : length • slope = finish • q - start • p := by
      rw [← h]; abel
    have h2 : slope = length⁻¹ • (length • slope) := by
      rw [inv_smul_smul₀ hlen.ne']
    rw [h2, h1]
    simp only [smul_sub, smul_smul, smul_neg, div_eq_inv_mul]
    abel
  · rintro ⟨a, b, ha, hb, rfl⟩
    refine ⟨start / a, start / a * b, div_pos hstart ha, mul_pos (div_pos hstart ha) hb, ?_⟩
    have h1 : start / a * a = start := div_mul_cancel₀ _ ha.ne'
    rw [smul_add, smul_smul, smul_smul, h1, smul_neg, add_neg_cancel_left]
