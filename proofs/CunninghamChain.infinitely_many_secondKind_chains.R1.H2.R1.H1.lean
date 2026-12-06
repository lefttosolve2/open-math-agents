import OMAReductions.R_CunninghamChain_infinitely_many_secondKind_chains_R1_H2_R1

theorem OMA.solution : OMA.R_CunninghamChain_infinitely_many_secondKind_chains_R1_H2_R1.H1 := by
  intro h k hk
  have hterm : ∀ m i : ℕ, CunninghamChain.secondKindTerm (6 * m + 1) i = 6 * 2 ^ i * m + 1 := by
    intro m i
    induction i with
    | zero => simp [CunninghamChain.secondKindTerm]
    | succ i ih =>
      rw [CunninghamChain.secondKindTerm, ih, pow_succ]
      have e : 6 * (2 ^ i * 2) * m = 2 * (6 * 2 ^ i * m) := by ring
      rw [e]
      generalize 6 * 2 ^ i * m = t
      omega
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨m, hBm, hprime, hnot⟩ := h k hk B
  refine ⟨6 * m + 1, ⟨by omega, fun i hi => ?_, ?_⟩, by omega⟩
  · rw [hterm]
    exact hprime i hi
  · rw [hterm]
    exact hnot
