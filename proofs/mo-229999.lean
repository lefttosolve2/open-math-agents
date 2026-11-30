import OMAStatements.S_mo_229999

theorem OMA.solution : type_of% @OMA.S_mo_229999.main := by
  intro S _ I R A B hR hA hB hnB hAB
  have hne : A ≠ B := fun h => hnB (h ▸ hA)
  have hcard := Finset.card_erase_add_one hA
  refine ⟨insert B (R.erase A), ?_, ?_, by simp [hne], by simp, ?_⟩
  · exact Finset.insert_subset hB ((Finset.erase_subset A R).trans hR)
  · rw [Finset.card_insert_of_notMem (fun hb => hnB (Finset.mem_of_mem_erase hb)), hcard]
  · intro x hx
    obtain ⟨J, hJ, hxJ⟩ := Finset.mem_biUnion.mp hx
    apply Finset.mem_biUnion.mpr
    by_cases hJA : J = A
    · exact ⟨B, by simp, hAB (hJA ▸ hxJ)⟩
    · exact ⟨J, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hJA,hJ⟩),hxJ⟩