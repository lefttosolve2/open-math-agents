import OMAStatements.S_mo_231932

-- Proof against a statement another account has sent (pull request 160527); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_231932.main)`.

theorem OMA.solution : type_of% @OMA.S_mo_231932.main := by
  intro p hp0 hp1
  have hq : 0 < 1 - p := by linarith
  constructor
  · intro x hx0 hx1
    by_cases h : x < p
    · simp only [OMA.S_mo_231932.enc, OMA.S_mo_231932.dec, if_pos h, ↓reduceIte]
      refine ⟨div_nonneg hx0 hp0.le, (div_lt_one hp0).mpr h, ?_⟩
      field_simp
    · simp only [OMA.S_mo_231932.enc, OMA.S_mo_231932.dec, if_neg h, Bool.false_eq_true, ↓reduceIte]
      have h' : p ≤ x := le_of_not_gt h
      refine ⟨div_nonneg (by linarith) hq.le, (div_lt_one hq).mpr (by linarith), ?_⟩
      field_simp
      ring
  · intro b u hu0 hu1
    cases b
    · simp only [OMA.S_mo_231932.enc, OMA.S_mo_231932.dec, Bool.false_eq_true, ↓reduceIte]
      have hn : ¬ (p + (1 - p) * u < p) := by nlinarith
      refine ⟨by nlinarith, by nlinarith, ?_⟩
      rw [if_neg hn]
      simp only [Prod.mk.injEq, true_and]
      field_simp
      ring
    · simp only [OMA.S_mo_231932.enc, OMA.S_mo_231932.dec, ↓reduceIte]
      have hn : p * u < p := by nlinarith
      refine ⟨by nlinarith, by nlinarith, ?_⟩
      rw [if_pos hn]
      simp only [Prod.mk.injEq, true_and]
      field_simp
