import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R18_H1_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H1_R1_H2_R1_H1_R1

/- Bound the number of shifts avoiding three that receive a Mersenne divisor from the support. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (¬ ∃ C : ℕ, (7 * 43 * 601 * 1201).Coprime C ∧ (c = 7^3 * C ∨ c = 7^4 * C)) →
    ∃ M : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1 + q^b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p →
        (S.filter (fun p => ¬ 3 ∣ 1+p ∧
          ∃ r ∈ S, (1+r).primeFactors.erase 2 = ∅ ∧ r ∣ 1+p)).card ≤ M

/- Bound the number of distinct support Mersenne divisors of a single shift. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (¬ ∃ C : ℕ, (7 * 43 * 601 * 1201).Coprime C ∧ (c = 7^3 * C ∨ c = 7^4 * C)) →
    ∃ M : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1 + q^b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p →
        ∀ p ∈ S, (S.filter (fun r => (1+r).primeFactors.erase 2 = ∅ ∧ r ∣ 1+p)).card ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H1_R1_H2_R1.H1 := by
  classical
  intro receivers width c odd pow exc
  obtain ⟨N, hN⟩ := receivers c odd pow exc
  obtain ⟨K, hK⟩ := width c odd pow exc
  refine ⟨(c.factorization 3 + 1 + N) * K, ?_⟩
  intro a S b u ha hs sub primes bal
  let D := S.filter (fun p => 3 ∣ 1+p)
  let T := S.filter (fun p => ¬ 3 ∣ 1+p ∧
    ∃ r ∈ S, (1+r).primeFactors.erase 2 = ∅ ∧ r ∣ 1+p)
  let F := fun p : ℕ => S.filter (fun r => (1+r).primeFactors.erase 2 = ∅ ∧ r ∣ 1+p)
  have hd : D.card ≤ c.factorization 3 + 1 :=
    OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H1_R1_H2_R1.shift_capacity
      odd.pos.ne' Nat.prime_three (by decide) (fun p h => (primes p h).1) bal
  have ht : T.card ≤ N := hN a S ha hs sub primes bal
  have hw (p) (h : p ∈ D ∪ T) : (F p).card ≤ K := by
    apply hK a S ha hs sub primes bal p
    rcases Finset.mem_union.mp h with e | e
    · exact (Finset.mem_filter.mp e).1
    · exact (Finset.mem_filter.mp e).1
  have size := Finset.card_union_le D T
  calc
    _ ≤ ((D ∪ T).biUnion F).card := by
      apply Finset.card_le_card
      intro r hr
      obtain ⟨rs, mer, p, ps, dvd⟩ := Finset.mem_filter.mp hr
      apply Finset.mem_biUnion.mpr
      refine ⟨p, ?_, Finset.mem_filter.mpr ⟨rs, mer, dvd⟩⟩
      by_cases e : 3 ∣ 1+p
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ps,e⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ps,e,r,rs,mer,dvd⟩)
    _ ≤ ∑ p ∈ D ∪ T, (F p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ D ∪ T, K := Finset.sum_le_sum hw
    _ = (D ∪ T).card * K := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H1_R1_H2_R1_H1_R1
