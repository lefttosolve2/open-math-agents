import OMAReductions.R_CunninghamChain_infinitely_many_firstKind_chains_R1_H2_R1_H1_R1

-- Step CunninghamChain.infinitely_many_firstKind_chains.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction CunninghamChain.infinitely_many_firstKind_chains.R1.H2.R1.H1.R1
-- Credit: @Stewasev
-- H1 :=

theorem OMA.solution : OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R1_H2_R1_H1_R1.H1 := by
  intro h L
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact ⟨0, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  obtain ⟨k, hk, hpr⟩ := h L hL
  have key : ∀ i : ℕ, CunninghamChain.firstKindTerm (6 * k - 1) i + 1 = 6 * k * 2 ^ i := by
    intro i
    induction i with
    | zero => simp [CunninghamChain.firstKindTerm]; omega
    | succ n ih =>
      simp only [CunninghamChain.firstKindTerm]
      rw [pow_succ]
      have : 2 * CunninghamChain.firstKindTerm (6 * k - 1) n + 1 + 1
          = 2 * (CunninghamChain.firstKindTerm (6 * k - 1) n + 1) := by ring
      rw [this, ih]; ring
  refine ⟨6 * k - 1, fun i hi => ?_⟩
  have e : CunninghamChain.firstKindTerm (6 * k - 1) i = 6 * k * 2 ^ i - 1 := by
    have := key i; omega
  rw [e]; exact hpr i hi
