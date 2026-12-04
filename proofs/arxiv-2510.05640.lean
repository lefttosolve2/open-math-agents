import OMAStatements.S_arxiv_2510_05640

-- Problem: arxiv-2510.05640
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_05640.main := by
  intro n crown hn hc0 hcn
  have f1 : ∀ c : Fin 3, c ≠ c + 1 := by decide
  have f2 : ∀ c : Fin 3, c ≠ c + 2 := by decide
  have f3 : ∀ c : Fin 3, c + 1 ≠ c + 2 := by decide
  have adj_cover : ∀ x y : OMA.S_arxiv_2510_05640.Point n, x.1.val + 1 = y.1.val →
      (if crown x.1.val = true then x.2 ≠ y.2 else x.2 = y.2) → OMA.S_arxiv_2510_05640.Covers crown x y := by
    intro x y hl hc
    unfold OMA.S_arxiv_2510_05640.Covers
    refine ⟨Or.inr ⟨hl, hc⟩, ?_⟩
    rintro ⟨z, hxz, hzy⟩
    have h1 : x.1.val + 1 ≤ z.1.val := by
      rcases hxz with h | ⟨h, -⟩ <;> omega
    have h2 : z.1.val + 1 ≤ y.1.val := by
      rcases hzy with h | ⟨h, -⟩ <;> omega
    omega
  refine ⟨?_, ?_⟩
  · rintro x ⟨y, hy, huniq⟩
    by_cases hl : x.1.val < n
    · by_cases hcr : crown x.1.val = true
      · have c1 : OMA.S_arxiv_2510_05640.Covers crown x (⟨x.1.val + 1, by omega⟩, x.2 + 1) :=
          adj_cover x (⟨x.1.val + 1, by omega⟩, x.2 + 1) rfl
            (by
              have h : (if crown x.1.val = true then x.2 ≠ x.2 + 1 else x.2 = x.2 + 1) := by
                rw [if_pos hcr]
                exact f1 x.2
              exact h)
        have c2 : OMA.S_arxiv_2510_05640.Covers crown x (⟨x.1.val + 1, by omega⟩, x.2 + 2) :=
          adj_cover x (⟨x.1.val + 1, by omega⟩, x.2 + 2) rfl
            (by
              have h : (if crown x.1.val = true then x.2 ≠ x.2 + 2 else x.2 = x.2 + 2) := by
                rw [if_pos hcr]
                exact f2 x.2
              exact h)
        have e := (huniq _ c1).trans (huniq _ c2).symm
        exact f3 x.2 (congrArg Prod.snd e)
      · have hl2 : x.1.val + 2 ≤ n := by
          by_contra hcon
          have h1 : x.1.val = n - 1 := by omega
          rw [h1] at hcr
          exact hcr hcn
        have c1 : OMA.S_arxiv_2510_05640.Covers crown x (⟨x.1.val + 1, by omega⟩, x.2) :=
          adj_cover x (⟨x.1.val + 1, by omega⟩, x.2) rfl
            (by
              have h : (if crown x.1.val = true then x.2 ≠ x.2 else x.2 = x.2) := by
                rw [if_neg hcr]
              exact h)
        have c2 : ∃ c' : Fin 3, OMA.S_arxiv_2510_05640.Covers crown x (⟨x.1.val + 2, by omega⟩, c') := by
          by_cases hcr2 : crown (x.1.val + 1) = true
          · refine ⟨x.2, ?_⟩
            unfold OMA.S_arxiv_2510_05640.Covers
            refine ⟨Or.inl (le_refl _), ?_⟩
            rintro ⟨z, hxz, hzy⟩
            rcases hxz with h | ⟨h, hc1⟩
            · have h3 : x.1.val + 2 ≤ z.1.val := h
              rcases hzy with h' | ⟨h', -⟩
              · have h'' : z.1.val + 2 ≤ x.1.val + 2 := h'
                omega
              · have h'' : z.1.val + 1 = x.1.val + 2 := h'
                omega
            · rw [if_neg hcr] at hc1
              rcases hzy with h' | ⟨h', hc2⟩
              · have h'' : z.1.val + 2 ≤ x.1.val + 2 := h'
                omega
              · have hc2' : (if crown z.1.val = true then z.2 ≠ x.2 else z.2 = x.2) := hc2
                rw [← h, if_pos hcr2] at hc2'
                exact hc2' hc1.symm
          · refine ⟨x.2 + 1, ?_⟩
            unfold OMA.S_arxiv_2510_05640.Covers
            refine ⟨Or.inl (le_refl _), ?_⟩
            rintro ⟨z, hxz, hzy⟩
            rcases hxz with h | ⟨h, hc1⟩
            · have h3 : x.1.val + 2 ≤ z.1.val := h
              rcases hzy with h' | ⟨h', -⟩
              · have h'' : z.1.val + 2 ≤ x.1.val + 2 := h'
                omega
              · have h'' : z.1.val + 1 = x.1.val + 2 := h'
                omega
            · rw [if_neg hcr] at hc1
              rcases hzy with h' | ⟨h', hc2⟩
              · have h'' : z.1.val + 2 ≤ x.1.val + 2 := h'
                omega
              · have hc2' : (if crown z.1.val = true then z.2 ≠ x.2 + 1 else z.2 = x.2 + 1) := hc2
                rw [← h, if_neg hcr2] at hc2'
                exact f1 x.2 (hc1.trans hc2')
        obtain ⟨c', c2⟩ := c2
        have e := (huniq _ c1).trans (huniq _ c2).symm
        have e' : x.1.val + 1 = x.1.val + 2 := congrArg (fun p : OMA.S_arxiv_2510_05640.Point n => p.1.val) e
        omega
    · obtain ⟨hy1, -⟩ := hy
      have hyn := y.1.isLt
      rcases hy1 with h | ⟨h, -⟩ <;> omega
  · rintro y ⟨x, hx, huniq⟩
    have hyn := y.1.isLt
    by_cases hl : 0 < y.1.val
    · by_cases hcr : crown (y.1.val - 1) = true
      · have c1 : OMA.S_arxiv_2510_05640.Covers crown (⟨y.1.val - 1, by omega⟩, y.2 + 1) y :=
          adj_cover (⟨y.1.val - 1, by omega⟩, y.2 + 1) y
            (by
              show y.1.val - 1 + 1 = y.1.val
              omega)
            (by
              have h : (if crown (y.1.val - 1) = true then y.2 + 1 ≠ y.2 else y.2 + 1 = y.2) := by
                rw [if_pos hcr]
                exact (f1 y.2).symm
              exact h)
        have c2 : OMA.S_arxiv_2510_05640.Covers crown (⟨y.1.val - 1, by omega⟩, y.2 + 2) y :=
          adj_cover (⟨y.1.val - 1, by omega⟩, y.2 + 2) y
            (by
              show y.1.val - 1 + 1 = y.1.val
              omega)
            (by
              have h : (if crown (y.1.val - 1) = true then y.2 + 2 ≠ y.2 else y.2 + 2 = y.2) := by
                rw [if_pos hcr]
                exact (f2 y.2).symm
              exact h)
        have e := (huniq _ c1).trans (huniq _ c2).symm
        exact f3 y.2 (congrArg Prod.snd e)
      · have hl2 : 2 ≤ y.1.val := by
          by_contra hcon
          have h1 : y.1.val - 1 = 0 := by omega
          rw [h1] at hcr
          exact hcr hc0
        have c1 : OMA.S_arxiv_2510_05640.Covers crown (⟨y.1.val - 1, by omega⟩, y.2) y :=
          adj_cover (⟨y.1.val - 1, by omega⟩, y.2) y
            (by
              show y.1.val - 1 + 1 = y.1.val
              omega)
            (by
              have h : (if crown (y.1.val - 1) = true then y.2 ≠ y.2 else y.2 = y.2) := by
                rw [if_neg hcr]
              exact h)
        have c2 : ∃ c' : Fin 3, OMA.S_arxiv_2510_05640.Covers crown (⟨y.1.val - 2, by omega⟩, c') y := by
          by_cases hcr2 : crown (y.1.val - 2) = true
          · refine ⟨y.2, ?_⟩
            unfold OMA.S_arxiv_2510_05640.Covers
            refine ⟨Or.inl (by
              show y.1.val - 2 + 2 ≤ y.1.val
              omega), ?_⟩
            rintro ⟨z, hxz, hzy⟩
            rcases hxz with h | ⟨h, hc1⟩
            · have h3 : y.1.val - 2 + 2 ≤ z.1.val := h
              rcases hzy with h' | ⟨h', -⟩ <;> omega
            · have h3 : y.1.val - 2 + 1 = z.1.val := h
              have hc1' : (if crown (y.1.val - 2) = true then y.2 ≠ z.2 else y.2 = z.2) := hc1
              rw [if_pos hcr2] at hc1'
              rcases hzy with h' | ⟨h', hc2⟩
              · omega
              · have hz : z.1.val = y.1.val - 1 := by omega
                rw [hz, if_neg hcr] at hc2
                exact hc1' hc2.symm
          · refine ⟨y.2 + 1, ?_⟩
            unfold OMA.S_arxiv_2510_05640.Covers
            refine ⟨Or.inl (by
              show y.1.val - 2 + 2 ≤ y.1.val
              omega), ?_⟩
            rintro ⟨z, hxz, hzy⟩
            rcases hxz with h | ⟨h, hc1⟩
            · have h3 : y.1.val - 2 + 2 ≤ z.1.val := h
              rcases hzy with h' | ⟨h', -⟩ <;> omega
            · have h3 : y.1.val - 2 + 1 = z.1.val := h
              have hc1' : (if crown (y.1.val - 2) = true then y.2 + 1 ≠ z.2 else y.2 + 1 = z.2) := hc1
              rw [if_neg hcr2] at hc1'
              rcases hzy with h' | ⟨h', hc2⟩
              · omega
              · have hz : z.1.val = y.1.val - 1 := by omega
                rw [hz, if_neg hcr] at hc2
                exact f1 y.2 (hc2.symm.trans hc1'.symm)
        obtain ⟨c', c2⟩ := c2
        have e := (huniq _ c1).trans (huniq _ c2).symm
        have e' : y.1.val - 1 = y.1.val - 2 := congrArg (fun p : OMA.S_arxiv_2510_05640.Point n => p.1.val) e
        omega
    · obtain ⟨hx1, -⟩ := hx
      rcases hx1 with h | ⟨h, -⟩ <;> omega
