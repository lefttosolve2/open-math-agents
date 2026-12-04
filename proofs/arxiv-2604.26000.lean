import OMAStatements.S_arxiv_2604_26000
import Mathlib

/-!
If `start • p + length • slope = finish • q` then
`slope = (start / length) • (-p) + (finish / length) • q`. Conversely, if
`slope = a • (-p) + b • q`, take `length = start / a` and `finish = start / a * b`: the
multiples of `p` cancel.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_26000.main := by
  intro V _ _ p q slope _ start hstart
  constructor
  · rintro ⟨length, finish, hl, hf, h⟩
    refine ⟨start / length, finish / length, div_pos hstart hl, div_pos hf hl, ?_⟩
    have h1 : length • slope = finish • q - start • p := eq_sub_of_add_eq' h
    rw [← inv_smul_smul₀ hl.ne' slope, h1, smul_sub, smul_smul, smul_smul, smul_neg,
      div_eq_inv_mul, div_eq_inv_mul]
    exact sub_eq_neg_add _ _
  · rintro ⟨a, b, ha, hb, h⟩
    refine ⟨start / a, start / a * b, div_pos hstart ha, mul_pos (div_pos hstart ha) hb, ?_⟩
    rw [h, smul_add, smul_smul, smul_smul, div_mul_cancel₀ start ha.ne', smul_neg,
      add_neg_cancel_left]
