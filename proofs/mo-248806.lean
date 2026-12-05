import OMAStatements.S_mo_248806

theorem OMA.solution : type_of% @OMA.S_mo_248806.main := by
  intro wins
  refine ⟨fun k hk => ?_, ?_, ?_⟩
  · rintro ⟨h1, h2⟩
    rcases Nat.lt_or_ge 1 k with hk' | hk'
    · apply h2 1 hk'
      simp [List.count_cons]
      omega
    · have : k = 1 := by omega
      subst this
      simp at h1
  · rintro ⟨h1, -⟩
    simp at h1
  · refine ⟨by simp, fun b hb => ?_⟩
    interval_cases b <;> simp
