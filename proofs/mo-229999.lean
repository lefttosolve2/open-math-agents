import OMAStatements.S_mo_229999

theorem OMA.solution : type_of% @OMA.S_mo_229999.main := by
  intro S _ I R A B hR hA hB hB' hAB
  have hne : A ≠ B := fun h => hB' (h ▸ hA)
  refine ⟨insert B (R.erase A), ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact hB
    · exact hR (Finset.mem_of_mem_erase hx)
  · rw [Finset.card_insert_of_notMem (fun h => hB' (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hA]
    have : 0 < R.card := Finset.card_pos.mpr ⟨A, hA⟩
    omega
  · intro h
    rw [Finset.mem_insert] at h
    rcases h with h | h
    · exact hne h
    · simp at h
  · exact Finset.mem_insert_self _ _
  · intro x hx
    rw [Finset.mem_biUnion] at hx ⊢
    obtain ⟨C, hC, hxC⟩ := hx
    by_cases hCA : C = A
    · subst hCA
      exact ⟨B, Finset.mem_insert_self _ _, hAB hxC⟩
    · exact ⟨C, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hCA, hC⟩), hxC⟩
