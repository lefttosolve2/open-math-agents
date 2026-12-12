import OMAStatements.S_mo_229999

theorem OMA.solution : type_of% @OMA.S_mo_229999.main := by



  intro S _ I R A B hR hA hB hB' hAB
  have hABne : A ≠ B := fun h => hB' (h ▸ hA)
  refine ⟨insert B (R.erase A), ?_, ?_, ?_, Finset.mem_insert_self B (R.erase A), ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hB
    · exact hR (Finset.mem_of_mem_erase hx)
  · have h1 : B ∉ R.erase A := fun h => hB' (Finset.mem_of_mem_erase h)
    rw [Finset.card_insert_of_notMem h1, Finset.card_erase_of_mem hA]
    have h2 : 0 < R.card := Finset.card_pos.mpr ⟨A, hA⟩
    omega
  · intro h
    rcases Finset.mem_insert.mp h with rfl | h
    · exact hABne rfl
    · exact (Finset.notMem_erase A R) h
  · intro x hx
    rw [Finset.mem_biUnion] at hx ⊢
    rcases hx with ⟨y, hy, hxy⟩
    by_cases hyA : y = A
    · have hxA : x ∈ A := hyA ▸ hxy
      exact ⟨B, Finset.mem_insert_self B (R.erase A), hAB hxA⟩
    · exact ⟨y, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hyA, hy⟩), hxy⟩
