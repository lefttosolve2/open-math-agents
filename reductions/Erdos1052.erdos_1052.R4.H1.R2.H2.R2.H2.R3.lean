import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R2_H2_R3

/-- For a > 3, a primitive prime divisor of 2^(2*a) - 1 has order 2*a
and hence divides 2^a + 1 and exceeds 2*a. This is the base-two
specialization of the Bang-Zsigmondy theorem past its exceptional exponent. -/
def H1 : Prop :=
  ∀ a : ℕ, 3 < a → ∃ p : ℕ, p.Prime ∧ p ∣ 2 ^ a + 1 ∧ 2 * a < p

/-- The open smoothness bound concerns only those primes of the odd part
that also divide the unitary divisor sum of the 2-part. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    2 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p ∈ n.primeFactors, p ∣ 2 ^ padicValNat 2 n + 1 → p ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R2.H2 := by
  rintro hPrime ⟨B, hB⟩
  refine ⟨max 3 B, fun n hn hmany => ?_⟩
  by_cases hsmall : padicValNat 2 n ≤ 3
  · exact hsmall.trans (le_max_left _ _)
  obtain ⟨p, hp, hd, hlarge⟩ := hPrime _ (by omega : 3 < padicValNat 2 n)
  have htwo : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, Nat.factorization_def n Nat.prime_two]
    omega
  have hfactor : 2 ^ padicValNat 2 n + 1 ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn, Nat.add_comm,
      ← Nat.factorization_def n Nat.prime_two]
    exact Finset.dvd_prod_of_mem _ htwo
  have hpn : p ∣ n := (hp.dvd_mul.mp (hd.trans hfactor)).resolve_left (by
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2) h
    omega)
  have hbound := hB n hn hmany p (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.2.ne'⟩) hd
  omega

end OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R2_H2_R3
