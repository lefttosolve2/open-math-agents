import OMAReductions.R_oeis_a248029_R1_H1_R1_H1_R1

-- Step oeis-a248029.R1.H1.R1.H1.R1.H2
-- Credit: @shingokmg
-- Method: n = ∏ p^(v_p n) with every v_p n even, so n = (∏ p^(v_p n / 2))^2.

theorem OMA.solution : OMA.R_oeis_a248029_R1_H1_R1_H1_R1.H2 := by
  intro n hn h
  refine ⟨n.primeFactors.prod (fun p => p ^ (n.factorization p / 2)), ?_⟩
  rw [← Finset.prod_mul_distrib]
  conv_lhs => rw [← Nat.factorization_prod_pow_eq_self hn]
  rw [Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_congr rfl (fun p hp => ?_)
  rw [← pow_add]
  congr 1
  obtain ⟨k, hk⟩ := h p hp
  omega
