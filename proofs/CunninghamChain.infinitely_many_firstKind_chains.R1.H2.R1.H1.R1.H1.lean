import OMAReductions.R_CunninghamChain_infinitely_many_firstKind_chains_R1_H2_R1_H1_R1

open CunninghamChain

theorem oma_fkt_add_one (p n : ℕ) : firstKindTerm p n + 1 = 2 ^ n * (p + 1) := by
  induction n with
  | zero => simp [firstKindTerm]
  | succ n ih =>
    rw [firstKindTerm, pow_succ]
    calc
      2 * firstKindTerm p n + 1 + 1 = 2 * (firstKindTerm p n + 1) := by ring
      _ = _ := by rw [ih]; ring

theorem OMA.solution : OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R1_H2_R1_H1_R1.H1 := by
  intro h L
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact ⟨0, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  · obtain ⟨k, hk, hpr⟩ := h L (by omega)
    refine ⟨6 * k - 1, fun i hi => ?_⟩
    have h1 : firstKindTerm (6 * k - 1) i + 1 = 6 * k * 2 ^ i := by
      rw [oma_fkt_add_one, show 6 * k - 1 + 1 = 6 * k by omega]
      ring
    rw [Nat.eq_sub_of_add_eq h1]
    exact hpr i hi
