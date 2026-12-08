import OMAStatements.S_mo_229999

open OMA.S_mo_229999

theorem OMA.solution : type_of% @OMA.S_mo_229999.main := by
  intro S inst I R A B hR hA hB hB' hAB
  have hABne : A ≠ B := by
    intro h
    subst B
    exact hB' hA
  refine ⟨insert B (R.erase A), ?_, ?_, ?_, ?_, ?_⟩
  · intro C hC
    simp only [Finset.mem_insert, Finset.mem_erase] at hC
    rcases hC with hCB | ⟨hCA, hCR⟩
    · simpa [hCB] using hB
    · exact hR hCR
  · have hBe : B ∉ R.erase A := by
      intro hBR
      exact hB' (Finset.mem_of_mem_erase hBR)
    rw [Finset.card_insert_of_notMem hBe]
    exact Finset.card_erase_add_one hA
  · intro hA'
    rcases Finset.mem_insert.mp hA' with hEq | hErase
    · exact hABne hEq
    · exact (Finset.mem_erase.mp hErase).1 rfl
  · exact Finset.mem_insert_self B (R.erase A)
  · intro x hx
    rw [Finset.mem_biUnion] at hx ⊢
    rcases hx with ⟨C, hCR, hxC⟩
    by_cases hCA : C = A
    · subst C
      exact ⟨B, Finset.mem_insert_self _ _, hAB hxC⟩
    · exact ⟨C, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hCA, hCR⟩), hxC⟩
