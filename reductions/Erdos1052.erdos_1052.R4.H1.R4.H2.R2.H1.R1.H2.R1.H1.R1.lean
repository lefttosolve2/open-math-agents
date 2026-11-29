import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R1_H2_R1_H1_R1

open Finset

/-- Bound the number of distinct powers of two occurring as exact two-parts. -/
def H1 : Prop :=
  ∃ L : ℕ, ∀ n : ℕ,
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    Erdos1052.IsUnitaryPerfect n →
    (∏ p ∈ S, (1 + (1 : ℚ) / (p : ℚ))) < 2 →
    (∑ p ∈ S, (1 : ℚ) / (p : ℚ)) < 1 →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 2)).card ≤
      n.factorization 3 →
    ∀ T ⊆ S, (∏ p ∈ T, (p + 1)) ∣ 2 * n →
      Nat.Coprime (∏ p ∈ T, (p + 1)) (∏ q ∈ S, q) → 
      (∀ p ∈ T, ∀ q ∈ T, p ≠ q → p + 1 ∣ q + 1 ∨ q + 1 ∣ p + 1) → 
      (T.image (fun p => (p + 1).factorization 2)).card ≤ L

/-- Bound chains whose shifted primes all have the same two-part. -/
def H2 : Prop :=
  ∃ L : ℕ, ∀ n : ℕ,
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    Erdos1052.IsUnitaryPerfect n →
    (∏ p ∈ S, (1 + (1 : ℚ) / (p : ℚ))) < 2 →
    (∑ p ∈ S, (1 : ℚ) / (p : ℚ)) < 1 →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 2)).card ≤
      n.factorization 3 →
    ∀ T ⊆ S, (∏ p ∈ T, (p + 1)) ∣ 2 * n →
      Nat.Coprime (∏ p ∈ T, (p + 1)) (∏ q ∈ S, q) → 
      (∀ p ∈ T, ∀ q ∈ T, p ≠ q → p + 1 ∣ q + 1 ∨ q + 1 ∣ p + 1) → 
      ∀ e : ℕ, (∀ p ∈ T, (p + 1).factorization 2 = e) → T.card ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R1_H2_R1.H1 := by
  classical
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  refine ⟨b * a, ?_⟩
  intro n S hn hp hs hm T hT hd hc hchain
  let v := fun p : ℕ => (p + 1).factorization 2
  have hi : (T.image v).card ≤ a := ha n hn hp hs hm T hT hd hc hchain
  refine (card_le_mul_card_image (f := v) T b ?_).trans (Nat.mul_le_mul_left b hi)
  intro e he
  let U := T.filter fun p => v p = e
  have hu : U ⊆ T := filter_subset _ _
  have hprod := prod_dvd_prod_of_subset U T (fun p => p + 1) hu
  exact hb n hn hp hs hm U (hu.trans hT) (hprod.trans hd) (hc.of_dvd_left hprod)
    (fun p h q k => hchain p (hu h) q (hu k)) e (fun p h => (mem_filter.mp h).2)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R1_H2_R1_H1_R1
