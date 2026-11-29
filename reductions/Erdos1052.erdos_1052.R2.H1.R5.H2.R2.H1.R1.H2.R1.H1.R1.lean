import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R1_H2_R1_H1_R1

-- For a fixed half-order d, bound the contribution of the factor q^d + 1.
-- The exponent of q in n must be an odd multiple of this half-order.
def H1 : Prop :=
  ∀ p d : ℕ, ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r = 1)).card →
    p ∈ n.primeFactors → p ≠ 2 → n.factorization p ≠ 1 →
    ∀ q ∈ n.primeFactors, 2 * d ∣ p - 1 → 0 < d →
      p ∣ q ^ d + 1 → (∀ i, 0 < i → i < d → ¬ p ∣ q ^ i + 1) →
      (∃ j : ℕ, n.factorization q = d * (2 * j + 1)) →
      (q ^ d + 1).factorization p ≤ C

-- The first exponent giving minus one is half the multiplicative order.
-- The remaining cofactor in the Fermat exponent contributes no extra p.
def H2 : Prop :=
  ∀ p q a : ℕ, p.Prime → p ≠ 2 → q.Prime → p ∣ 1 + q ^ a →
    ∃ d : ℕ, d < p ∧ 2 * d ∣ p - 1 ∧ 0 < d ∧ p ∣ q ^ d + 1 ∧
      (∀ i, 0 < i → i < d → ¬ p ∣ q ^ i + 1) ∧
      (∃ j : ℕ, a = d * (2 * j + 1)) ∧
      (q ^ (p - 1) - 1).factorization p = (q ^ d + 1).factorization p

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R1_H2_R1.H1 := by
  intro hbound horder p
  choose C hC using hbound p
  refine ⟨(Finset.range p).sup C, ?_⟩
  intro n hn hfour hp hodd hrep q hq hd
  obtain ⟨d, hlt, hdiv, hpos, hminus, hfirst, hexp, heq⟩ :=
    horder p q _ (Nat.prime_of_mem_primeFactors hp) hodd (Nat.prime_of_mem_primeFactors hq) hd
  rw [heq]
  exact (hC d n hn hfour hp hodd hrep q hq hdiv hpos hminus hfirst hexp).trans
    (Finset.le_sup (f := C) (Finset.mem_range.mpr hlt))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R1_H2_R1_H1_R1
