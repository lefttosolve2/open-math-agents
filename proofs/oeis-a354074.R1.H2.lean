import OMAReductions.R_oeis_a354074_R1

theorem OMA.solution : OMA.R_oeis_a354074_R1.H2 := by
  intro d p hd hp hN
  have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
  set m := ((p - 1) * d + 1).factorization p
  have hpow : (p - 1) * d + 1 = p ^ m := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self (by omega : (p - 1) * d + 1 ≠ 0)]
    rw [Finsupp.prod, Nat.support_factorization, hN, Finset.prod_singleton]
  have hsum : ∑ j ∈ Finset.range m, p ^ j = d := by
    rw [Nat.geomSum_eq hp2, ← hpow, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by omega : 0 < p - 1)]
  have hm2 : 2 ≤ m := by
    by_contra h
    have : m < 2 := by omega
    interval_cases m <;> simp at hsum <;> omega
  exact ⟨m - 1, by omega, by rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)]⟩
