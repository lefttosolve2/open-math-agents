import OMAReductions.R_CunninghamChain_infinitely_many_secondKind_chains_R1_H2_R1

/-!
Proof of `OMA.R_CunninghamChain_infinitely_many_secondKind_chains_R1_H2_R1.H1`:
for any `m` and `i`, `secondKindTerm (6 * m + 1) i = 6 * 2 ^ i * m + 1`, so arbitrarily large
valid `m` produce arbitrarily large starting primes `6 * m + 1` of second-kind Cunningham chains
of exact length `k ≥ 2`.
-/

private lemma secondKindTerm_six_mul_add_one (m i : ℕ) :
    CunninghamChain.secondKindTerm (6 * m + 1) i = 6 * 2 ^ i * m + 1 := by
  induction i with
  | zero => simp [CunninghamChain.secondKindTerm]
  | succ i ih =>
    rw [CunninghamChain.secondKindTerm, ih]
    have hsub : 2 * (6 * 2 ^ i * m + 1) - 1 = 2 * (6 * 2 ^ i * m) + 1 := by omega
    rw [hsub]
    ring

theorem OMA.solution : OMA.R_CunninghamChain_infinitely_many_secondKind_chains_R1_H2_R1.H1 := by
  intro h k hk
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨m, hm, hprime, hnotprime⟩ := h k hk B
  refine ⟨6 * m + 1, ?_, by omega⟩
  refine ⟨by omega, ?_, ?_⟩
  · intro i hi
    rw [secondKindTerm_six_mul_add_one]
    exact hprime i hi
  · rw [secondKindTerm_six_mul_add_one]
    exact hnotprime
