import OMAReductions.R_JugglerConjecture_juggler_conjecture_R2_H1_R1

open JugglerConjecture Filter

theorem OMA.solution : OMA.R_JugglerConjecture_juggler_conjecture_R2_H1_R1.H1 := by
  intro h n hn ht
  obtain ⟨B, hB⟩ := h n hn
  obtain ⟨K, hK⟩ := (tendsto_atTop.mp ht (B + 1)).exists_forall_of_atTop
  obtain ⟨k, hKk, hkB⟩ := hB K
  have hge := hK k hKk
  omega
