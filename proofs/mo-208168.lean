import OMAStatements.S_mo_208168

theorem OMA.solution : type_of% @OMA.S_mo_208168.main := by
  intro n L h hLip
  let q0 : Fin (2 * n + 1) := ⟨0, by omega⟩
  refine ⟨fun q x => if q = q0 then x else 0, fun q p x => if q = q0 then h p x else 0,
    ?_, ?_, ?_⟩
  · intro q
    by_cases hq : q = q0
    · subst hq
      simp only [↓reduceIte]
      exact LipschitzWith.id
    · simp only [hq, ↓reduceIte]
      exact (LipschitzWith.const (0 : ℝ)).weaken bot_le
  · intro q p
    by_cases hq : q = q0
    · subst hq
      simp only [↓reduceIte]
      exact hLip p
    · simp only [hq, ↓reduceIte]
      exact (LipschitzWith.const (0 : ℝ)).weaken bot_le
  · intro x
    rw [Finset.sum_eq_single q0]
    · simp
    · intro q _ hq
      simp [hq]
    · intro hmem
      exact absurd (Finset.mem_univ q0) hmem
