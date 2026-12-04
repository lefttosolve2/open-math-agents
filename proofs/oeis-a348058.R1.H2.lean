import OMAReductions.R_oeis_a348058_R1

theorem OMA.solution : OMA.R_oeis_a348058_R1.H2 := by
  intro n k hk h2k hd
  have hk0 : k ≠ 0 := by omega
  have h2mem : 2 ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2k, hk0⟩
  have hpf : (2 * k).primeFactors = k.primeFactors := by
    rw [Nat.primeFactors_mul two_ne_zero hk0, Nat.prime_two.primeFactors]
    exact Finset.union_eq_right.mpr (Finset.singleton_subset_iff.mpr h2mem)
  have hsum : (∑ p ∈ k.primeFactors, (2 * k) / p) = 2 * ∑ p ∈ k.primeFactors, k / p := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    exact Nat.mul_div_assoc 2 (Nat.dvd_of_mem_primeFactors hp)
  rw [hpf, hsum, ← mul_add]
  exact mul_dvd_mul_left 2 hd
