import OMAReductions.R_Erdos1154_erdos_1154_parts_i_R2

-- Step Erdos1154.erdos_1154.parts.i.R2.H3: hypothesis H3 of reduction Erdos1154.erdos_1154.parts.i.R2
-- Credit: @Whiteoak789
-- H3 := ∀ G : AddSubgroup ℝ, ∀ R : Subring ℝ,
--     (G : Set ℝ) ⊆ (R : Set ℝ) → dimH (G : Set ℝ) ≤ dimH (R : Set ℝ)

theorem OMA.solution : OMA.R_Erdos1154_erdos_1154_parts_i_R2.H3 := by
  intro G R h
  exact dimH_mono h

