import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R3.H2.R1
-- Credit: @idyllize
-- H1 := ∀ (T m : ℕ) (E : Finset ℕ), E ⊆ range T → E.card + m < T → m < (range T \ E).card

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1.H1 := by
  intro T m E hE h
  have key := Finset.card_sdiff_add_card_eq_card hE
  rw [Finset.card_range] at key
  omega
