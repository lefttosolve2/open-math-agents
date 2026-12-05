import OMAReductions.R_oeis_a294925_R1

-- Step oeis-a294925.R1.H1
/-! B = product of the first r primes: positive, even (it contains 2), squarefree (pairwise coprime primes),
and has exactly r prime factors. -/

theorem OMA.solution : OMA.R_oeis_a294925_R1.H1 := by
  intro r hr
  set s := (Finset.range r).image (Nat.nth Nat.Prime) with hs
  have hprime : ∀ p ∈ s, p.Prime := by
    intro p hp; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp; exact Nat.prime_nth_prime i
  have hcard : s.card = r := by
    rw [Finset.card_image_of_injective _ (Nat.nth_injective Nat.infinite_setOfPred_prime), Finset.card_range]
  refine ⟨∏ p ∈ s, p, Finset.prod_pos fun p hp => (hprime p hp).pos, ?_, ?_, ?_⟩
  · apply Finset.dvd_prod_of_mem
    exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hr, Nat.nth_prime_zero_eq_two⟩
  · have hsq : Squarefree (∏ p ∈ s, p) := by
      apply Finset.squarefree_prod_of_pairwise_isCoprime
      · intro p hp q hq hne
        exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hprime p hp) (hprime q hq)).mpr hne)
      · intro p hp; exact Irreducible.squarefree (hprime p hp)
    exact hsq
  · have hne : (∏ p ∈ s, p) ≠ 0 := (Finset.prod_pos fun p hp => (hprime p hp).pos).ne'
    have hsq : Squarefree (∏ p ∈ s, p) := by
      apply Finset.squarefree_prod_of_pairwise_isCoprime
      · intro p hp q hq hne
        exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hprime p hp) (hprime q hq)).mpr hne)
      · intro p hp; exact Irreducible.squarefree (hprime p hp)
    rw [← ArithmeticFunction.cardFactors_apply,
      ← (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree hne).mpr hsq]
    have : ArithmeticFunction.cardDistinctFactors (∏ p ∈ s, p) = (∏ p ∈ s, p).primeFactors.card :=
      Nat.add_zero _
    rw [this, Nat.primeFactors_prod hprime, hcard]
