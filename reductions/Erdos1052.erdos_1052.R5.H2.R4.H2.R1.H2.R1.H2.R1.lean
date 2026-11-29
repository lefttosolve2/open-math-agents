import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R4_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R5_H2_R4_H2_R1_H2_R1_H2_R1

-- A bounded set of primes meets the nonunit odd cofactors at each level.
def H1 : Prop :=
  ∃ C K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors.erase 2,
      2 * padicValNat 2 n < q →
      (1 + q ^ n.factorization q).factorization 2 + C < padicValNat 2 n →
      (1 + q ^ n.factorization q).factorization 2 + ((n.primeFactors.erase 2).erase q).card ≤
        padicValNat 2 n + 1 →
      ((n.factorization q = 1 ∧
        ((1 + q).factorization 2).Prime ∧
        q = 2 ^ (1 + q).factorization 2 - 1 ∧
        q % 4 = 3 ∧
        2 * padicValNat 2 n + 2 ≤ 2 ^ (1 + q).factorization 2) ∨
       (∃ r ∈ (n.primeFactors.erase 2).erase q,
        r ∣ (1 + q ^ n.factorization q) / 2 ^ (1 + q ^ n.factorization q).factorization 2 ∧
        2 ^ (1 + q ^ n.factorization q).factorization 2 * r ≤ 1 + q ^ n.factorization q)) →
      q ^ n.factorization q ∣ (∏ p ∈ n.primeFactors.erase q, (1 + p ^ n.factorization p)) →
      ∀ t : ℕ,
        let level := n.primeFactors.filter fun p =>
          (1 + p ^ n.factorization p).factorization 2 = t
        let oddPart := fun p : ℕ => (1 + p ^ n.factorization p) / 2 ^ t
        ∃ S : Finset ℕ, S.card ≤ K ∧ ∀ p ∈ level, ∃ r ∈ S,
          ((r.Prime ∧ r ∣ oddPart p) ∨ (r = 1 ∧ oddPart p = 1))

-- Bound the incidence of each prime, with label one reserved for unit cofactors.
def H2 : Prop :=
  ∃ C K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors.erase 2,
      2 * padicValNat 2 n < q →
      (1 + q ^ n.factorization q).factorization 2 + C < padicValNat 2 n →
      (1 + q ^ n.factorization q).factorization 2 + ((n.primeFactors.erase 2).erase q).card ≤
        padicValNat 2 n + 1 →
      ((n.factorization q = 1 ∧
        ((1 + q).factorization 2).Prime ∧
        q = 2 ^ (1 + q).factorization 2 - 1 ∧
        q % 4 = 3 ∧
        2 * padicValNat 2 n + 2 ≤ 2 ^ (1 + q).factorization 2) ∨
       (∃ r ∈ (n.primeFactors.erase 2).erase q,
        r ∣ (1 + q ^ n.factorization q) / 2 ^ (1 + q ^ n.factorization q).factorization 2 ∧
        2 ^ (1 + q ^ n.factorization q).factorization 2 * r ≤ 1 + q ^ n.factorization q)) →
      q ^ n.factorization q ∣ (∏ p ∈ n.primeFactors.erase q, (1 + p ^ n.factorization p)) →
      ∀ t : ℕ,
        let level := n.primeFactors.filter fun p =>
          (1 + p ^ n.factorization p).factorization 2 = t
        let oddPart := fun p : ℕ => (1 + p ^ n.factorization p) / 2 ^ t
        ∀ r : ℕ, (level.filter fun p =>
          ((r.Prime ∧ r ∣ oddPart p) ∨ (r = 1 ∧ oddPart p = 1))).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R5_H2_R4_H2_R1_H2_R1.H2 := by
  rintro ⟨C, A, cover⟩ ⟨D, B, incidence⟩
  refine ⟨C + D, A * B, ?_⟩
  intro n hn q hq hlarge hgap hbudget hshift hsupply t
  let level := n.primeFactors.filter fun p =>
    (1 + p ^ n.factorization p).factorization 2 = t
  let oddPart := fun p : ℕ => (1 + p ^ n.factorization p) / 2 ^ t
  let group := fun r : ℕ => level.filter fun p =>
    (r.Prime ∧ r ∣ oddPart p) ∨ (r = 1 ∧ oddPart p = 1)
  obtain ⟨S, hS, hcover⟩ :=
    cover n hn q hq hlarge (by omega) hbudget hshift hsupply t
  have hsize : ∀ r, (group r).card ≤ B :=
    incidence n hn q hq hlarge (by omega) hbudget hshift hsupply t
  have hsub : level ⊆ S.biUnion group := by
    intro p hp
    obtain ⟨r, hr, hpr⟩ := hcover p hp
    exact Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_filter.mpr ⟨hp, hpr⟩⟩
  calc
    level.card ≤ (S.biUnion group).card := Finset.card_le_card hsub
    _ ≤ ∑ r ∈ S, (group r).card := Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ S, B := Finset.sum_le_sum fun r _ => hsize r
    _ = S.card * B := by simp
    _ ≤ A * B := Nat.mul_le_mul_right B hS

end OMA.R_Erdos1052_erdos_1052_R5_H2_R4_H2_R1_H2_R1_H2_R1
