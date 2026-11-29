import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H3_R2

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H3_R2_H2_R1

/-- A p-free exponent contributing a plus factor detects at most the
valuation of the Fermat difference at the same base. -/
def H1 : Prop :=
  ∀ p q e : ℕ, p.Prime → p ≠ 2 → q.Prime → 0 < e → p ∣ q ^ e + 1 →
    (q ^ (e / p ^ e.factorization p) + 1).factorization p ≤
      (q ^ (p - 1) - 1).factorization p

/-- Uniformly exclude high-order Wieferich congruences on contributing
pairs of primes in unitary perfect numbers with large support. -/
def H2 : Prop :=
  ∃ k : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 10 ≤ n.primeFactors.card →
    ∀ p ∈ n.primeFactors.erase 2, ∀ q ∈ n.primeFactors,
      p ∣ q ^ n.factorization q + 1 → ¬ p ^ (k + 1) ∣ q ^ (p - 1) - 1

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H3_R2.H2 := by
  rintro transfer ⟨k, hk⟩
  refine ⟨k, ?_⟩
  intro n hn hs p hp q hq e hd
  obtain ⟨hodd, hmem⟩ := Finset.mem_erase.mp hp
  have pp := Nat.prime_of_mem_primeFactors hmem
  have qp := Nat.prime_of_mem_primeFactors hq
  have he := qp.factorization_pos_of_dvd hn.2.ne' (Nat.mem_primeFactors.mp hq).2.1
  apply (transfer p q _ pp hodd qp he hd).trans
  by_contra! h
  apply hk n hn hs p hp q hq hd
  exact dvd_trans (pow_dvd_pow p (Nat.succ_le_of_lt h)) (Nat.ordProj_dvd (q ^ (p - 1) - 1) p)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H3_R2_H2_R1
