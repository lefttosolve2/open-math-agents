import OMAStatements.S_arxiv_2611_14110

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_14110.main := by
  intro k V V' _ _ _ _ _ ε ε' hε hε'
  refine ⟨?_, ?_⟩
  · intro a b v hvc
    apply sub_eq_zero.mp
    apply hε
    intro c
    rw [sub_mul, map_sub, hvc c, sub_self]
  · intro Φ h2 h3
    have hmul : ∀ a b, Φ (a * b) = Φ a * Φ b := by
      intro a b
      apply sub_eq_zero.mp
      apply hε'
      intro c'
      obtain ⟨c, rfl⟩ := Φ.surjective c'
      rw [sub_mul, map_sub, h2 (a * b) c, h3 a b c, sub_self]
    refine ⟨hmul, ?_⟩
    have h1 : Φ 1 * 1 = 1 * 1 := by
      obtain ⟨u, hu⟩ := Φ.surjective (1 : V')
      calc Φ 1 * 1 = Φ 1 * Φ u := by rw [hu]
        _ = Φ (1 * u) := (hmul 1 u).symm
        _ = Φ u := by rw [one_mul]
        _ = 1 := hu
        _ = 1 * 1 := (one_mul 1).symm
    simpa using h1
