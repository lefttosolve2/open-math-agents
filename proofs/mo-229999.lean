import OMAStatements.S_mo_229999
/-- Take `R' = insert B (R.erase A)`; `A ≠ B` since `B ∉ R`, and `A ⊆ B` keeps the union. -/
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
    have := Finset.card_pos.mpr ⟨A, hA⟩
    omega
  · simp [hne]
  · simp
  · intro x hx
    simp only [Finset.mem_biUnion, id] at hx ⊢
    obtain ⟨C, hC, hxC⟩ := hx
    by_cases hCA : C = A
    · subst hCA
      exact ⟨B, Finset.mem_insert_self _ _, hAB hxC⟩
    · exact ⟨C, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hCA, hC⟩), hxC⟩
