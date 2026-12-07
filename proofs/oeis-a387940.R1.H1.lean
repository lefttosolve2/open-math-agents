import OMAReductions.R_oeis_a387940_R1

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a387940_R1.H1 := fun n a b =>
  have ⟨p, _, h, q⟩ := (by decide +kernel : ∀ n ≤ 300, 1 ≤ n → ∃ p < 32, p.Prime ∧ (p + 2 * n).Prime) n a b
  ⟨_, Nat.squarefree_mul_iff.2 ⟨(Nat.coprime_primes h q).2 (by omega), h.squarefree, q.squarefree⟩, h.mul_isAlmostPrime_two q, n + p, by ring⟩
