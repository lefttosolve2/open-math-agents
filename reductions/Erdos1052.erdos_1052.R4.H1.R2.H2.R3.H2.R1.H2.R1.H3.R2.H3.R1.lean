import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3_H2_R1_H2_R1_H3_R2

/-! Count dyadic bins by covering them with the bins reached by each source prime. -/

open scoped Classical

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3_H2_R1_H2_R1_H3_R2_H3_R1

/-- Bound the number of repeated source primes admitting a square divisor
from the support at a nontrivial divisor of their exponent. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun q => ∃ d ∈ (n.factorization q).divisors,
      1 < d ∧ ∃ p ∈ n.primeFactors, p^2 ∣ 1 + q^d)).card ≤ A

/-- For one source, bound the occupied scales of square divisors in
the support across all nontrivial divisors of the source exponent. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ q ∈ n.primeFactors,
    ((n.primeFactors.filter (fun p => ∃ d ∈ (n.factorization q).divisors,
      1 < d ∧ p^2 ∣ 1 + q^d)).image Nat.log2).card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3_H2_R1_H2_R1_H3_R2.H3 := by
  rintro ⟨A, hA⟩ ⟨C, hC⟩
  refine ⟨A*C, fun n hn => ?_⟩
  let S := n.primeFactors.filter (fun q => ∃ d ∈ (n.factorization q).divisors,
    1 < d ∧ ∃ p ∈ n.primeFactors, p^2 ∣ 1 + q^d)
  let bins := fun q : ℕ => (n.primeFactors.filter (fun p =>
    ∃ d ∈ (n.factorization q).divisors, 1 < d ∧ p^2 ∣ 1 + q^d)).image Nat.log2
  apply le_trans (Finset.card_le_card (t := S.biUnion bins) ?_)
  · apply le_trans (Finset.card_biUnion_le)
    calc
      ∑ q ∈ S, (bins q).card ≤ ∑ q ∈ S, C :=
        Finset.sum_le_sum fun q hq => hC n hn q (Finset.mem_filter.mp hq).1
      _ = S.card * C := by simp
      _ ≤ A*C := Nat.mul_le_mul_right C (hA n hn)
  · intro b hb
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨pm, q, qm, d, hd, large, _, sq, _⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr
      ⟨qm, d, hd, large, p, pm, sq⟩, Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨pm, d, hd, large, sq⟩)⟩

end OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3_H2_R1_H2_R1_H3_R2_H3_R1
