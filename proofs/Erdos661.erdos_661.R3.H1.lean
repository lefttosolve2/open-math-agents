import OMAReductions.R_Erdos661_erdos_661_R3
-- Step Erdos661.erdos_661.R3.H1: hypothesis H1 of reduction Erdos661.erdos_661.R3
-- Credit: @ehsanmok
-- Every squared distance is a sum of two squares below R + 1 in an allowed residue class, so the
-- image lies in the filtered range (sum-of-two-squares criterion Nat.eq_sq_add_sq_iff).

theorem OMA.solution : OMA.R_Erdos661_erdos_661_R3.H1 := by
  intro A B q R C sq h
  apply Finset.card_le_card
  intro t ht
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨h1, h2⟩ := h p hp
  simp only [Finset.mem_filter, Finset.mem_range]
  refine ⟨by omega, h2, ?_⟩
  intro r hr h3
  have hs : ∃ x y : ℕ, sq p = x ^ 2 + y ^ 2 := ⟨_, _, rfl⟩
  have := Fact.mk (Nat.prime_of_mem_primeFactors hr)
  exact Nat.eq_sq_add_sq_iff.mp hs r hr h3
