import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R1

-- Step Erdos1052.erdos_1052.R2.H2.R2.H2.R3.H1.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R2.H2.R3.H1.R1
-- Credit: @defvs
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R1.H2 := by
  intro c hc _ a S
  dsimp only
  intro _ hSsub hSp heq
  have hodd : ∀ q ∈ S, Odd q := by
    intro q hq
    have hq3 : 3 ≤ q := (Finset.mem_Icc.mp (hSsub hq)).1
    exact (hSp q hq).1.odd_of_ne_two (by omega)
  have hc0 : c ≠ 0 := by obtain ⟨j, hj⟩ := hc; omega
  have hu0 : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p _ => by positivity)
  have hp10 : (∏ q ∈ S, (1 + q)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q _ => by positivity)
  have hp0 : (∏ q ∈ S, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (hSp q hq).1.ne_zero)
  have hsum1 : (∏ q ∈ S, (1 + q)).factorization 2 = ∑ q ∈ S, (1 + q).factorization 2 :=
    Nat.factorization_prod_apply (fun q _ => by positivity)
  have hsum2 : (∏ q ∈ S, q).factorization 2 = 0 := by
    rw [Nat.factorization_prod_apply (fun q hq => (hSp q hq).1.ne_zero)]
    apply Finset.sum_eq_zero
    intro q hq
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    obtain ⟨k, hk⟩ := h
    obtain ⟨j, hj⟩ := hodd q hq
    omega
  have hc2 : c.factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    obtain ⟨k, hk⟩ := h
    obtain ⟨j, hj⟩ := hc
    omega
  have key := congrArg (fun x => x.factorization 2) heq
  rw [Nat.factorization_mul hu0 hp10, Finsupp.add_apply, hsum1,
    Nat.factorization_mul (by positivity) hp0, Finsupp.add_apply, hsum2,
    Nat.factorization_mul two_ne_zero (by positivity), Finsupp.add_apply,
    Nat.factorization_mul (by positivity) hc0, Finsupp.add_apply, hc2,
    Nat.Prime.factorization_self Nat.prime_two, Nat.factorization_pow_self Nat.prime_two] at key
  have hle : (∑ t ∈ S, (1 + t).factorization 2) ≤ a + 1 := by omega
  refine ⟨hle, le_trans ?_ hle⟩
  rw [Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro q hq
  have h2 : 2 ∣ 1 + q := by
    obtain ⟨j, hj⟩ := hodd q hq
    exact ⟨j + 1, by omega⟩
  exact Nat.prime_two.factorization_pos_of_dvd (by positivity) h2
