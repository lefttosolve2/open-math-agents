import OMAStatements.S_mo_353633
open Matrix Finset in
theorem OMA.solution : type_of% @OMA.S_mo_353633.main := by
  intro K _ _ n k x h
  subst h
  set S := univ.image x
  choose f _ hf using fun i => mem_image.1 (S.equivFin.symm i).2
  apply le_antisymm
  · calc S.card = (vandermonde fun i => (S.equivFin.symm i).1).rank := by
          rw [rank_of_det_ne_zero (det_vandermonde_ne_zero_iff.2 fun a b h => S.equivFin.symm.injective (Subtype.ext h))]; simp
      _ ≤ _ := by
          convert (vandermonde x).rank_submatrix_le f (Fin.castLE (card_image_le.trans_eq (card_fin n)))
          ext; simp [vandermonde_apply, hf]
  · rw [show vandermonde x = (vandermonde x).submatrix (f ∘ fun i => S.equivFin ⟨x i, by simp [S]⟩) id by ext; simp [vandermonde_apply, hf]]
    exact ((vandermonde x).submatrix f id).rank_submatrix_le _ id |>.trans (rank_le_height _)
