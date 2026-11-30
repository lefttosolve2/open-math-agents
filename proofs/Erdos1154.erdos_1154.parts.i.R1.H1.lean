import OMAReductions.R_Erdos1154_erdos_1154_parts_i_R1

-- Credit: @Oceanswave
/-! Boundary subring resolution (`a = 0` via `⊥`, `a = 1` via `⊤`) and `ENNReal.ofReal` bridge
(`Erdos1154.erdos_1154.parts.i.R1.H1`). -/

open scoped ENNReal
open Set MeasureTheory

theorem OMA.solution : OMA.R_Erdos1154_erdos_1154_parts_i_R1.H1 := by
  intro h2 a ha
  by_cases ha0 : a = 0
  · subst ha0
    refine ⟨⊥, Set.Countable.dimH_zero <| (countable_range ((↑) : ℤ → ℝ)).mono ?_⟩
    simpa using SetLike.coe_subset_coe.2 (bot_le : (⊥ : Subring ℝ) ≤ (Int.castRingHom ℝ).range)
  · by_cases ha1 : a = 1
    · subst ha1
      refine ⟨⊤, ?_⟩
      rw [Subring.coe_top]
      exact Real.dimH_univ
    · have ha_pos : 0 < a := pos_iff_ne_zero.mpr ha0
      have ha_lt1 : a < 1 := lt_of_le_of_ne ha.2 ha1
      have ha_ne_top : a ≠ ⊤ := ne_top_of_lt ha_lt1
      have htr_pos : 0 < a.toReal := ENNReal.toReal_pos ha0 ha_ne_top
      have htr_lt1 : a.toReal < 1 := by
        have h1 : a.toReal < (1 : ℝ≥0∞).toReal :=
          (ENNReal.toReal_lt_toReal ha_ne_top ENNReal.one_ne_top).mpr ha_lt1
        simpa using h1
      obtain ⟨R, hR⟩ := h2 a.toReal htr_pos htr_lt1
      refine ⟨R, ?_⟩
      rw [hR, ENNReal.ofReal_toReal ha_ne_top]
