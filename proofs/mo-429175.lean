import OMAStatements.S_mo_429175

theorem OMA.solution : type_of% @OMA.S_mo_429175.main := by
  intro A B
  suffices h : ∃ u v : ℤ, (u ≠ 0 ∨ v ≠ 0) ∧
      (u : ℚ) * (A 0 0 : ℚ) - (v : ℚ) * (B 0 0 : ℚ) = 0 by
    obtain ⟨u, v, hne, hzero⟩ := h
    refine ⟨u, v, hne, fun i => if i = 0 then 1 else 0, ?_, ?_⟩
    · intro hx
      have h₀ := congrFun hx (0 : Fin 3)
      simp at h₀
    · simpa [Fin.sum_univ_three] using hzero
  by_cases h : A 0 0 = 0 ∧ B 0 0 = 0
  · exact ⟨1, 0, Or.inl (by norm_num), by simp [h.1]⟩
  · refine ⟨B 0 0, A 0 0, ?_, by ring⟩
    by_cases hB : B 0 0 = 0
    · exact Or.inr (fun hA => h ⟨hA, hB⟩)
    · exact Or.inl hB
