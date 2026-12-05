import OMAReductions.R_CunninghamChain_infinitely_many_secondKind_chains_R1_H2_R1

-- Step CunninghamChain.infinitely_many_secondKind_chains.R1.H2.R1.H1: hypothesis H1 of reduction CunninghamChain.infinitely_many_secondKind_chains.R1.H2.R1
-- Credit: @ryanchard

theorem OMA.solution : OMA.R_CunninghamChain_infinitely_many_secondKind_chains_R1_H2_R1.H1 := by
  intro h k hk
  have key : ∀ m i : ℕ, CunninghamChain.secondKindTerm (6 * m + 1) i = 6 * 2 ^ i * m + 1 := by
    intro m i
    induction i with
    | zero => simp [CunninghamChain.secondKindTerm]
    | succ i ih =>
      rw [CunninghamChain.secondKindTerm, ih, pow_succ]
      generalize 2 ^ i = t
      have : 6 * (t * 2) * m = 2 * (6 * t * m) := by ring
      rw [this]; omega
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨m, hm, hpr, hnp⟩ := h k hk a
  refine ⟨6 * m + 1, ⟨by omega, fun i hi => by rw [key]; exact hpr i hi, by rw [key]; exact hnp⟩, by omega⟩

