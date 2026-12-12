import OMAStatements.S_oeis_a163767

-- Shorter proof. Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a163767.lean (via LTS Wiki)
open OMA.S_oeis_a163767 Finset Nat
theorem OMA.solution : type_of% @OMA.S_oeis_a163767.main := by
  intro s h
  set n := ∏ p ∈ s, p
  have sq : Squarefree n :=
    squarefree_prod_of_pairwise_isCoprime
      (fun p hp q hq e => coprime_iff_isRelPrime.mp ((coprime_primes (h p hp) (h q hq)).2 e))
      (fun p hp => (h p hp).prime.squarefree)
  have E := card_finMulAntidiag_of_squarefree (d := n) sq
  rw [ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset, toFinset_factors,
      show n.primeFactors = s from primeFactors_prod h] at E
  rw [← E, ← card_eq_finsetCard]
  unfold a
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight fun f => by simp [sq.ne_zero]
