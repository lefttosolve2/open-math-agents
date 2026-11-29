import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R1_H2_R1_H2_R1

open Finset

/-- Bound the number of occupied 2-adic valuations among incomparable shifts. -/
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
      (∀ p ∈ T, ∀ q ∈ T, p ≠ q → ¬ (p + 1 ∣ q + 1)) →
      (T.image (fun p => (p + 1).factorization 2)).card ≤ L

/-- Bound the width within one exact 2-adic valuation, uniformly in that valuation. -/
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
      (∀ p ∈ T, ∀ q ∈ T, p ≠ q → ¬ (p + 1 ∣ q + 1)) →
      ∀ e : ℕ, (∀ p ∈ T, (p + 1).factorization 2 = e) → T.card ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R1_H2_R1.H2 := by
  rintro ⟨d, hd⟩ ⟨w, hw⟩
  refine ⟨d * w, ?_⟩
  intro n S hn hp hs hm T hT hdiv hcop ha
  let v := fun p : ℕ => (p + 1).factorization 2
  have him : (T.image v).card ≤ d := hd n hn hp hs hm T hT hdiv hcop ha
  have hf (e : ℕ) : (T.filter (fun p => v p = e)).card ≤ w := by
    let U := T.filter (fun p => v p = e)
    have hu : U ⊆ T := filter_subset _ _
    have hprod := prod_dvd_prod_of_subset U T (fun p => p + 1) hu
    exact hw n hn hp hs hm U (hu.trans hT) (hprod.trans hdiv) (hcop.of_dvd_left hprod)
      (fun p hpu q hqu => ha p (hu hpu) q (hu hqu)) e
      (fun p hpu => (mem_filter.mp hpu).2)
  calc
    T.card = _ := card_eq_sum_card_image v T
    _ ≤ ∑ _e ∈ T.image v, w := sum_le_sum fun e _ => hf e
    _ = (T.image v).card * w := by simp
    _ ≤ d * w := Nat.mul_le_mul_right w him

end OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R1_H2_R1_H2_R1
