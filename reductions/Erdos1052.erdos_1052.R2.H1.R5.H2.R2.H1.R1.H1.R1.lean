import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R2_H1_R5 (balance_eq)

-- Odd square divisors of individual unitary factors have bounded prime base.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ q ∈ n.primeFactors, ∀ p : ℕ, p.Prime → p ≠ 2 →
      p ^ 2 ∣ 1 + q ^ n.factorization q → p ≤ A

-- Odd primes shared by two distinct unitary factors are bounded.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ q ∈ n.primeFactors, ∀ r ∈ n.primeFactors, q ≠ r →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + q ^ n.factorization q →
      p ∣ 1 + r ^ n.factorization r → p ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R1.H1 := by
  rintro ⟨A, ha⟩ ⟨B, hb⟩
  refine ⟨max A B, ?_⟩
  intro n hn hf p hp hodd hrep
  have prime := Nat.prime_of_mem_primeFactors hp
  let f := fun q : ℕ => 1 + q ^ n.factorization q
  have hpos (q : ℕ) : f q ≠ 0 := by dsimp [f]; omega
  have hprod : ∏ q ∈ n.primeFactors, f q = 2 * n := balance_eq hn
  have hd : p ∣ ∏ q ∈ n.primeFactors, f q := by
    rw [hprod]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp) 2
  obtain ⟨q, hq, hdq⟩ := (prime.prime.dvd_finsetProd_iff _).mp hd
  by_cases shared : ∃ r ∈ n.primeFactors, q ≠ r ∧ p ∣ f r
  · obtain ⟨r, hr, hne, hdr⟩ := shared
    exact (hb n hn hf q hq r hr hne p prime hodd hdq hdr).trans (le_max_right _ _)
  have hv := congrArg (fun m : ℕ => m.factorization p) hprod
  change (∏ r ∈ n.primeFactors, f r).factorization p = (2 * n).factorization p at hv
  rw [Nat.factorization_prod_apply (fun r _ => hpos r),
    Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
    Nat.prime_two.factorization, Finsupp.single_eq_of_ne hodd, zero_add,
    Finset.sum_eq_single_of_mem q hq] at hv
  · have hnz : n.factorization p ≠ 0 := by
      simpa only [← Nat.support_factorization, Finsupp.mem_support_iff] using hp
    apply le_trans (ha n hn hf q hq p prime hodd ?_) (le_max_left _ _)
    apply (prime.pow_dvd_iff_le_factorization (hpos q)).mpr
    change 2 ≤ (f q).factorization p
    omega
  · intro r hr hrq
    exact Nat.factorization_eq_zero_of_not_dvd (fun hdr => shared ⟨r, hr, Ne.symm hrq, hdr⟩)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R1_H1_R1
