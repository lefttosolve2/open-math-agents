import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R4_H1_R4

-- Shorter proof (the first solve keeps its credit): compare 2-adic valuations of both sides of the balance identity.
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R4_H1_R4.H1 := by
  rintro c a S ⟨c, rfl⟩ ha hS h
  have z : ∀ p ∈ S, p ≠ 0 := fun p hp => (hS p hp).1.ne_zero
  have e : ∑ p ∈ S, p.factorization 2 = 0 := Finset.sum_eq_zero fun p hp => by
    simp [(hS p hp).1.factorization, Finsupp.single_apply]
    rintro rfl
    exact (hS 2 hp).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _)
  have := congrArg (·.factorization 2) h
  rw [Nat.factorization_mul (Finset.prod_ne_zero_iff.2 fun q _ => by positivity) (Finset.prod_ne_zero_iff.2 fun p _ => by positivity), Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.2 z), Nat.factorization_prod (S := S) fun p _ => by positivity, Nat.factorization_prod z, ← mul_assoc, ← pow_succ'] at this
  simp only [Finsupp.add_apply, Finsupp.finsetSum_apply, e] at this
  rw [Nat.factorization_mul (by positivity) (by omega)] at this
  simpa [Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2 ∣ 2 * c + 1), Nat.prime_two.factorization_self] using this
