import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R4_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R6_H3_R4_H2_R1_H2_R1_H1_R1

/-- Bound the number of distinct orders occurring among the prime divisors. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, (Erdos1052.IsUnitaryPerfect n ∧ Even (padicValNat 2 n) ∧ 50 ≤ padicValNat 2 n ∧
    ¬ 3 ∣ n ∧
    11 ≤ (n.primeFactors.erase 2).card ∧
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 ∧
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) ∧
    (∀ p ∈ n.primeFactors.erase 2,
      7 ≤ p ^ n.factorization p ∧ p ^ n.factorization p % 6 = 1) ∧
    ∃ r ∈ n.primeFactors.erase 2,
      r % 3 = 2 ∧ Even (n.factorization r) ∧
      r ∣ 2 ^ padicValNat 2 n + 1 ∧
      r * (2 ^ padicValNat 2 n + 1) ∣ n / 2 ^ padicValNat 2 n) →
    Even (n.primeFactors.erase 2).card →
    ∀ p ∈ n.primeFactors,
    let S := (p ^ n.factorization p + 1).primeFactors
    let ord := fun q : ℕ => orderOf (p : ZMod q)
    (S.image ord).card ≤ C

/-- Bound the number of prime divisors realizing any one order. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, (Erdos1052.IsUnitaryPerfect n ∧ Even (padicValNat 2 n) ∧ 50 ≤ padicValNat 2 n ∧
    ¬ 3 ∣ n ∧
    11 ≤ (n.primeFactors.erase 2).card ∧
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 ∧
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) ∧
    (∀ p ∈ n.primeFactors.erase 2,
      7 ≤ p ^ n.factorization p ∧ p ^ n.factorization p % 6 = 1) ∧
    ∃ r ∈ n.primeFactors.erase 2,
      r % 3 = 2 ∧ Even (n.factorization r) ∧
      r ∣ 2 ^ padicValNat 2 n + 1 ∧
      r * (2 ^ padicValNat 2 n + 1) ∣ n / 2 ^ padicValNat 2 n) →
    Even (n.primeFactors.erase 2).card →
    ∀ p ∈ n.primeFactors,
    let S := (p ^ n.factorization p + 1).primeFactors
    let ord := fun q : ℕ => orderOf (p : ZMod q)
    ∀ d : ℕ, (S.filter (fun q => ord q = d)).card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H3_R4_H2_R1_H2_R1.H1 := by
  classical
  rintro ⟨A, ha⟩ ⟨B, hb⟩
  refine ⟨A * B, ?_⟩
  intro n hn he p hp
  let S := (p ^ n.factorization p + 1).primeFactors
  let ord := fun q : ℕ => orderOf (p : ZMod q)
  let fiber := fun d => S.filter (fun q => ord q = d)
  have cover : S ⊆ (S.image ord).biUnion fiber := by
    intro q hq
    exact Finset.mem_biUnion.mpr ⟨ord q, Finset.mem_image_of_mem _ hq,
      Finset.mem_filter.mpr ⟨hq, rfl⟩⟩
  calc
    S.card ≤ _ := Finset.card_le_card cover
    _ ≤ ∑ d ∈ S.image ord, (fiber d).card := Finset.card_biUnion_le
    _ ≤ ∑ _d ∈ S.image ord, B := Finset.sum_le_sum (fun d _ => hb n hn he p hp d)
    _ = (S.image ord).card * B := by simp
    _ ≤ A * B := Nat.mul_le_mul_right B (ha n hn he p hp)

end OMA.R_Erdos1052_erdos_1052_R6_H3_R4_H2_R1_H2_R1_H1_R1
