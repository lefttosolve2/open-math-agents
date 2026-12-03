import OMAStatements.S_arxiv_2303_13030

open Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_2303_13030.main := by
  intro m n G H _ _ f q q' x Y Λ Λ' R hq hinj hx hY hf
  ext i j
  have h1 := congrArg f (hx i j)
  rw [map_mul, map_mul, map_mul, map_zpow, hf, hf, hq] at h1
  rw [hY] at h1
  have h2 := mul_right_cancel h1
  have h3 := hinj h2
  rw [← h3]
  simp only [Matrix.mul_apply, dotProduct, mulVec, transpose_apply, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring
