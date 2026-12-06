import OMAStatements.S_mo_292152

theorem OMA.solution : type_of% @OMA.S_mo_292152.main := by
  intro a b hab ha hb
  have hclosure : AddSubmonoid.closure ({a,b,a+b} : Set ℕ) = AddSubmonoid.closure ({a,b} : Set ℕ) := by
    apply le_antisymm
    · apply AddSubmonoid.closure_le.mpr
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact AddSubmonoid.subset_closure (by simp)
      · exact AddSubmonoid.subset_closure (by simp)
      · exact AddSubmonoid.add_mem _ (AddSubmonoid.subset_closure (by simp)) (AddSubmonoid.subset_closure (by simp))
    · apply AddSubmonoid.closure_mono
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      tauto
  rw [frobeniusNumber_iff, hclosure, ← frobeniusNumber_iff]
  exact frobeniusNumber_pair hab ha hb