import OMAStatements.S_arxiv_2611_19371

open OMA.S_arxiv_2611_19371 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_19371.main := by
  intro n w q p
  have memR : ∀ i j : Fin n, toLex (i, j) ∈ rothe w ↔ j < w i ∧ i < w.symm j := by
    intro i j; rfl
  have memI : ∀ i k : Fin n, toLex (i, k) ∈ inversions w ↔ i < k ∧ w k < w i := by
    intro i k; rfl
  have leL : ∀ a b c d : Fin n, toLex (a, b) ≤ toLex (c, d) ↔ a < c ∨ a = c ∧ b ≤ d := by
    intro a b c d; exact Prod.Lex.toLex_le_toLex
  constructor
  · rintro ⟨hmem, hmax⟩
    rw [memR] at hmem
    obtain ⟨hp1, hp2⟩ := hmem
    refine ⟨(memI _ _).2 ⟨hp2, by simpa using hp1⟩, ?_⟩
    intro b hb
    obtain ⟨⟨i, k⟩, rfl⟩ := toLex.surjective b
    rw [memI] at hb
    obtain ⟨hb1, hb2⟩ := hb
    have hR := hmax ((memR i (w k)).2 ⟨hb2, by simpa using hb1⟩)
    rw [leL] at hR ⊢
    rcases hR with h | ⟨h1, h2⟩
    · exact Or.inl h
    · refine Or.inr ⟨h1, ?_⟩
      by_contra hk
      push Not at hk
      rcases lt_or_gt_of_ne (w.injective.ne hk.ne) with hlt | hgt
      · simp only [Equiv.apply_symm_apply] at hlt
        exact absurd h2 (not_le.2 hlt)
      · have hR2 := hmax ((memR (w.symm p) (w k)).2 ⟨hgt, by simpa using hk⟩)
        rw [leL] at hR2
        rcases hR2 with h | ⟨h1', _⟩
        · exact absurd hp2 (not_lt.2 h.le)
        · exact absurd hp2 (by rw [h1']; exact lt_irrefl q)
  · rintro ⟨hmem, hmax⟩
    rw [memI] at hmem
    obtain ⟨hp2, hp1⟩ := hmem
    simp only [Equiv.apply_symm_apply] at hp1
    refine ⟨(memR _ _).2 ⟨hp1, hp2⟩, ?_⟩
    intro b hb
    obtain ⟨⟨i, j⟩, rfl⟩ := toLex.surjective b
    rw [memR] at hb
    obtain ⟨hb1, hb2⟩ := hb
    have hI := hmax ((memI i (w.symm j)).2 ⟨hb2, by simpa using hb1⟩)
    rw [leL] at hI ⊢
    rcases hI with h | ⟨h1, h2⟩
    · exact Or.inl h
    · refine Or.inr ⟨h1, ?_⟩
      subst h1
      rcases eq_or_lt_of_le h2 with heq | hlt
      · have : j = p := by
          have := congrArg w heq
          simpa using this
        exact this.le
      · rcases lt_or_gt_of_ne (w.injective.ne hlt.ne) with hlt2 | hgt2
        · simp only [Equiv.apply_symm_apply] at hlt2
          exact hlt2.le
        · simp only [Equiv.apply_symm_apply] at hgt2
          have hI2 := hmax ((memI (w.symm j) (w.symm p)).2 ⟨hlt, by simpa using hgt2⟩)
          rw [leL] at hI2
          rcases hI2 with h | ⟨h1', _⟩
          · exact absurd hb2 (not_lt.2 h.le)
          · exact absurd hb2 (by rw [h1']; exact lt_irrefl i)
