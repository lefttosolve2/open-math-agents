import OMAReductions.R_CunninghamChain_infinitely_many_firstKind_chains_R1_H2_R1_H1_R1

/-!
Closed-form proof of `OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R1_H2_R1_H1_R1.H1`:
we show `CunninghamChain.firstKindTerm (6 * k - 1) i = 6 * k * 2 ^ i - 1` for `1 ≤ k`,
reducing prefix primality of first-kind Cunningham chains to the mod-6 exponential pattern.
-/

private lemma firstKindTerm_add_one (p : ℕ) :
    ∀ i : ℕ, CunninghamChain.firstKindTerm p i + 1 = (p + 1) * 2 ^ i
  | 0 => by simp [CunninghamChain.firstKindTerm]
  | i + 1 => by
    have ih := firstKindTerm_add_one p i
    simp only [CunninghamChain.firstKindTerm, pow_succ]
    linarith

private lemma firstKindTerm_six_mul_sub_one {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    CunninghamChain.firstKindTerm (6 * k - 1) i = 6 * k * 2 ^ i - 1 := by
  have h := firstKindTerm_add_one (6 * k - 1) i
  have h6 : 6 * k - 1 + 1 = 6 * k := by omega
  rw [h6] at h
  omega

theorem OMA.solution : OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R1_H2_R1_H1_R1.H1 := by
  intro h L
  cases L with
  | zero =>
    exact ⟨2, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ n =>
    obtain ⟨k, hk, hprime⟩ := h (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
    refine ⟨6 * k - 1, fun i hi => ?_⟩
    rw [firstKindTerm_six_mul_sub_one hk i]
    exact hprime i hi
