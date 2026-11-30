import OMAStatements.S_mo_108612

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_108612.main := by
  intro n
  refine (Set.finite_Iic (n * (n + 1).factorial)).subset ?_
  intro x hx
  change x.totient = n at hx
  change x ≤ n * (n + 1).factorial
  rcases Nat.eq_zero_or_pos x with rfl | hxpos
  · exact Nat.zero_le _
  have hn : 0 < n := hx ▸ Nat.totient_pos.mpr hxpos
  have primeBounds : x.primeFactors ⊆ Finset.Ico 1 (n + 2) := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p - 1 ∣ n := by
      rw [← hx, ← Nat.totient_prime hprime]
      exact Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)
    have hle := Nat.le_of_dvd hn hdvd
    exact Finset.mem_Ico.mpr ⟨hprime.one_lt.le, by omega⟩
  have productBound : (∏ p ∈ x.primeFactors, p) ≤ (n + 1).factorial := by
    apply Nat.le_of_dvd (Nat.factorial_pos _)
    have hdvd := Finset.prod_dvd_prod_of_subset _ _ id primeBounds
    simpa [Finset.prod_Ico_eq_prod_range, Nat.add_comm 1,
      Finset.prod_range_add_one_eq_factorial] using hdvd
  calc
    x ≤ x * ∏ p ∈ x.primeFactors, (p - 1) :=
      Nat.le_mul_of_pos_right _ (Finset.prod_pos fun p hp =>
        Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt)
    _ = n * ∏ p ∈ x.primeFactors, p := by rw [← hx, Nat.totient_mul_prod_primeFactors]
    _ ≤ n * (n + 1).factorial := Nat.mul_le_mul_left _ productBound
