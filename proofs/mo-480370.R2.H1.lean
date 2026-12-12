import OMAReductions.R_mo_480370_R2

-- Credit to @bigdegenenergy for the inclusion-chain reduction.

theorem OMA.solution : OMA.R_mo_480370_R2.H1 := by
  intro m F hsize hchain
  have small {U V : Finset (Fin m)} (hU : U ∈ F) (hV : V ∈ F)
      (hcard : U.card ≤ V.card) : U ⊆ V := by
    rcases hchain U hU V hV with h | h
    · exact h
    · have heq : V = U := Finset.eq_of_subset_of_card_le h hcard
      rw [heq]
  have hF : F.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨B, hB, hmin⟩ := Finset.exists_min_image F Finset.card hF
  have hcardErase := Finset.card_erase_add_one hB
  have hErase : (F.erase B).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨A, hA, hnext⟩ := Finset.exists_min_image (F.erase B) Finset.card hErase
  have hAF : A ∈ F := Finset.mem_of_mem_erase hA
  refine ⟨A, hAF, B, hB, ?_, ?_⟩
  · apply Finset.nonempty_iff_ne_empty.mpr
    intro hd
    exact (Finset.mem_erase.mp hA).1
      (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hd)
        (small hB hAF (hmin A hAF)))
  · intro C hC x hx
    exact small hAF (Finset.mem_of_mem_erase hC) (hnext C hC) (Finset.mem_sdiff.mp hx).1
