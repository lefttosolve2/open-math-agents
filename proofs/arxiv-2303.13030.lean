import OMAStatements.S_arxiv_2303_13030

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_13030.main := by
  intro m n G H _ _ f q q' x Y Λ Λ' R hfq hinj hx hY hfx
  ext i j
  have h1 := congrArg f (hx i j)
  rw [map_mul, map_mul, map_mul, map_zpow, hfq, hfx i, hfx j] at h1
  have h2 := hY (fun k => R k i) (fun k => R k j)
  have h3 : q' ^ (Λ i j) = q' ^ (dotProduct (fun k => R k i) (Matrix.mulVec Λ' (fun k => R k j))) :=
    mul_right_cancel (h1.symm.trans h2)
  have h4 := hinj h3
  rw [h4]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring
