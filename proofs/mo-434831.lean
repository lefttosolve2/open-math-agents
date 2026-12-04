import OMAStatements.S_mo_434831

theorem OMA.solution : type_of% @OMA.S_mo_434831.main := by
  intro v hv
  constructor
  · obtain ⟨i, _, hmax⟩ := Finset.exists_max_image Finset.univ
      (fun j : Fin 3 => |v j|) ⟨0, Finset.mem_univ 0⟩
    obtain ⟨ε, hε, hvalue⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ε * v i = |v i| := by
      by_cases hi : 0 ≤ v i
      · exact ⟨1, Or.inl rfl, by simp [abs_of_nonneg hi]⟩
      · exact ⟨-1, Or.inr rfl, by simp [abs_of_neg (lt_of_not_ge hi)]⟩
    refine ⟨i, ε, hε, ?_⟩
    rw [hvalue]
    exact ⟨abs_nonneg _, hv i, fun j => hmax j (Finset.mem_univ j)⟩
  · intro i j hi hj
    by_contra hne
    exact (lt_asymm (hi j (Ne.symm hne))) (hj i hne)
