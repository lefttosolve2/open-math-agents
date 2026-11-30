import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R1_H1_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R1_H1_R1_H2_R2_H1_R1

-- Two distinct local factors supply two copies of the odd prime.
def H1 : Prop :=
  ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n → p.Prime → p ≠ 2 →
    ∀ q ∈ n.primeFactors, ∀ r ∈ n.primeFactors, q ≠ r →
      p ∣ 1 + q ^ n.factorization q → p ∣ 1 + r ^ n.factorization r →
      p ^ 2 ∣ n

-- Bound the exponent at two when a large odd prime square divides the number.
def H2 : Prop :=
  ∃ T A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → T < p → p ^ 2 ∣ n →
      n.factorization 2 ≤ A

-- Each odd prime-power component contributes an even local sum.
def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    n.primeFactors.card ≤ n.factorization 2 + 2

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R1_H1_R1_H2_R2.H1 := by
  rintro hs ⟨T, A, ha⟩ hc
  refine ⟨T, A + 2, ?_⟩
  rintro n hn hf ⟨p, hp, ho, ht, q, hq, r, hr, hne, hdiv, hdiv'⟩
  have hsq := hs n p hn hp ho q hq r hr hne hdiv hdiv'
  exact (hc n hn).trans (Nat.add_le_add_right (ha n hn hf p hp ho ht hsq) 2)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R1_H1_R1_H2_R2_H1_R1
