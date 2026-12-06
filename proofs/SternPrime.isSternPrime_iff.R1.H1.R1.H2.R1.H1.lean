import OMAReductions.R_SternPrime_isSternPrime_iff_R1_H1_R1_H2_R1

-- Step SternPrime.isSternPrime_iff.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction SternPrime.isSternPrime_iff.R1.H1.R1.H2.R1
-- Credit: @ToshikiShimizu

theorem OMA.solution : OMA.R_SternPrime_isSternPrime_iff_R1_H1_R1_H2_R1.H1 := by
  intro h q hq hstern
  obtain ⟨b, hb, hlt, hp⟩ := h q hq hstern.1
  exact False.elim (hstern.2 ⟨q - 2 * b ^ 2, b, hp, hb, by omega⟩)
