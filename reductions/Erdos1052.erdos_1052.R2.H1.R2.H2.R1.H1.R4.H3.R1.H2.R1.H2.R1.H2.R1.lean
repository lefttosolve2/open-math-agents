import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H3_R1_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H3_R1_H2_R1_H2_R1_H2_R1

-- Each selected Euler factor contributes at least one copy of the odd prime.
def H1 : Prop :=
  ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n → p.Prime → p ≠ 2 →
    ∀ s : Finset ℕ, s ⊆ n.primeFactors →
      (∀ q ∈ s, p ∣ q ^ n.factorization q + 1) → s.card ≤ n.factorization p

-- Uniform valuation bound at primes congruent to five modulo eight.
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p : ℕ, p.Prime → p % 8 = 5 → n.factorization p ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H3_R1_H2_R1_H2_R1.H2 := by
  rintro hcount ⟨K, hK⟩
  refine ⟨K, ?_⟩
  intro n hn hc p hp hm d _hd
  apply le_trans _ (hK n hn hc p hp hm)
  apply hcount n p hn hp (by omega) _ (Finset.filter_subset _ _)
  intro q hq
  obtain ⟨_, ho, hdvd, heq⟩ := Finset.mem_filter.mp hq
  rw [← heq] at hdvd
  have hpow := orderOf_dvd_iff_pow_eq_one.mp hdvd
  rw [(Nat.odd_iff.mpr ho).neg_pow] at hpow
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  linear_combination -hpow

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H3_R1_H2_R1_H2_R1_H2_R1
