import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H1_R1

/-! Primes supplied by the fixed core lie in the prime support of its positive divisor-sum product. -/
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H1_R1.H1 := by
  classical
  intro c
  let D := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  have hD : D ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro q hq
    omega
  refine ⟨D.primeFactors.card, fun A => ⟨0, ?_⟩⟩
  intro n hn
  dsimp only
  intro hP U hU hc horder hnonempty hm hlarge
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hpP, hpA, hpd⟩ := Finset.mem_filter.mp hp
  have hpprime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpP).1
  exact hpprime.mem_primeFactors hpd hD
