import OMAReductions.R_Erdos329_erdos_329_variants_converse_implication_R1

-- Step Erdos329.erdos_329.variants.converse_implication.R1.H2: hypothesis H2 of reduction Erdos329.erdos_329.variants.converse_implication.R1
-- Credit: @Whiteoak789
-- H2 := ∀ (S : Set ℝ) (c : ℝ), S.Nonempty → c < 1 → (∀ x ∈ S, x ≤ c) → sSup S ≠ 1

theorem OMA.solution : OMA.R_Erdos329_erdos_329_variants_converse_implication_R1.H2 := by
  intro S c hne hc hle h
  have : sSup S ≤ c := csSup_le hne hle
  linarith

