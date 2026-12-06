import OMAReductions.R_SternPrime_isSternPrime_iff_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_SternPrime_isSternPrime_iff_R1_H1_R1_H2_R1.H1 := by
  intro h q hq hS
  exfalso
  obtain ⟨hqp, hnot⟩ := hS
  obtain ⟨b, hb, hlt, hpr⟩ := h q hq hqp
  exact hnot ⟨q - 2 * b ^ 2, b, hpr, hb, by omega⟩
