import OMAStatements.S_arxiv_1807_09640

theorem OMA.solution : type_of% @OMA.S_arxiv_1807_09640.main := by
  constructor
  · intro t
    ext <;> simp [OMA.S_arxiv_1807_09640.inverseBaseChange, OMA.S_arxiv_1807_09640.baseChange]
  · ext p
    constructor
    · rintro ⟨t, rfl⟩
      have hexists : ∀ w : ℂ, ∃ z : ℂ, z ^ 2 = w := by
        intro w
        by_cases hw : w = 0
        · exact ⟨0, by simp [hw]⟩
        · refine ⟨Complex.exp (Complex.log w / 2), ?_⟩
          rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hw]
      obtain ⟨d, hd⟩ := hexists (t.1 ^ 2 / 2 - 4 * t.2)
      obtain ⟨z₁, hz₁⟩ := hexists ((t.1 + d) / 2)
      obtain ⟨z₂, hz₂⟩ := hexists ((t.1 - d) / 2)
      refine ⟨(z₁, z₂), ?_⟩
      simp only [OMA.S_arxiv_1807_09640.restrictedQuotient, OMA.S_arxiv_1807_09640.baseChange]
      ext
      · rw [hz₁, hz₂]; ring
      · rw [hz₁, hz₂]
        linear_combination -1 / 4 * hd
      · rw [hz₁, hz₂]
        linear_combination (t.1 / 24) * hd
      · rfl
    · rintro ⟨z, rfl⟩
      refine ⟨OMA.S_arxiv_1807_09640.inverseBaseChange
        (OMA.S_arxiv_1807_09640.restrictedQuotient z), ?_⟩
      simp only [OMA.S_arxiv_1807_09640.inverseBaseChange,
        OMA.S_arxiv_1807_09640.restrictedQuotient, OMA.S_arxiv_1807_09640.baseChange]
      ext <;> ring
