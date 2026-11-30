import OMAReductions.R_mse_2049089_R1
-- Step mse-2049089.R1.H2: hypothesis H2 of reduction mse-2049089.R1
-- Credit: @ehsanmok

theorem OMA.solution : OMA.R_mse_2049089_R1.H2 := by
  intro n limit w edge H
  have hbound : ∀ (l : List (Fin n)) (j : Fin n), (l ++ [j]).IsChain edge →
      (l.map w).sum + w j ≤ limit := by
    intro l j hc
    rcases hl : l ++ [j] with _ | ⟨v, rest⟩
    · simp at hl
    · have h1 := H v rest (hl ▸ hc)
      rw [← hl] at h1
      simpa using h1
  let S : Fin n → Set ℕ := fun j =>
    {s | ∃ l : List (Fin n), (l ++ [j]).IsChain edge ∧ s = (l.map w).sum}
  have hbdd : ∀ j, BddAbove (S j) := by
    intro j
    refine ⟨limit, ?_⟩
    rintro s ⟨l, hc, rfl⟩
    have := hbound l j hc
    omega
  have hne : ∀ j, (S j).Nonempty := by
    intro j
    exact ⟨0, [], by simpa using List.isChain_singleton (R := edge) j, by simp⟩
  have hmem : ∀ j, sSup (S j) ∈ S j := fun j => Nat.sSup_mem (hne j) (hbdd j)
  refine ⟨fun j => sSup (S j), ?_, ?_⟩
  · intro i
    obtain ⟨l, hc, hl⟩ := hmem i
    simp only
    rw [hl]
    exact hbound l i hc
  · intro i j e
    obtain ⟨l, hc, hl⟩ := hmem i
    simp only
    rw [hl]
    have hc2 : ((l ++ [i]) ++ [j]).IsChain edge := by
      refine List.IsChain.append hc (List.isChain_singleton j) ?_
      intro x hx y hy
      simp [List.getLast?_append] at hx hy
      subst hx
      subst hy
      exact e
    have hin : ((l ++ [i]).map w).sum ∈ S j := ⟨l ++ [i], hc2, rfl⟩
    have := le_csSup (hbdd j) hin
    simpa using this
