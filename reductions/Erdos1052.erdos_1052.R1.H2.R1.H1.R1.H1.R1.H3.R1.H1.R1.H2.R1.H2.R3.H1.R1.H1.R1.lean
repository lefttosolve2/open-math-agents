import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R3.H1.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R3.H1.R1.H1
-- Credit: @proxical

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H1_R1_H1_R1

open scoped BigOperators

/-- The number of Mersenne primes in the residual support is uniformly bounded. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ (a b f : ℕ) (D : Finset ℕ), 0 < a → a % 2 = 0 →
    b ≤ a → a ≤ b + 1209 → f ≤ 763 →
    (∀ p ∈ D, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) →
    (2 ^ a + 1) * (∏ p ∈ D, (p + 1)) = 2 ^ b * 3 ^ f * (∏ p ∈ D, p) →
    (D.filter (fun p => (p + 1).primeFactors ⊆ ({2} : Finset ℕ))).card ≤ K

/-- Uniformly bound shifts coprime to 3 with exactly one support divisor whose shift is also coprime to 3. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ (a b f : ℕ) (D : Finset ℕ), 0 < a → a % 2 = 0 →
    b ≤ a → a ≤ b + 1209 → f ≤ 763 →
    (∀ p ∈ D, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) →
    (2 ^ a + 1) * (∏ p ∈ D, (p + 1)) = 2 ^ b * 3 ^ f * (∏ p ∈ D, p) →
    let G := D.filter (fun p => ¬ 3 ∣ p + 1)
    (G.filter (fun p => (G.filter (fun q => q ∣ p + 1)).card = 1)).card ≤ K

/-- Count the divisors supplied by a set of shifts, using uniqueness of the supplier. -/
theorem sum_card_shiftDivisors_le {D S T : Finset ℕ}
    (hS : S ⊆ D) (hT : T ⊆ D)
    (unique : ∀ {q p r : ℕ}, q ∈ D → p ∈ D → r ∈ D →
      q ∣ p + 1 → q ∣ r + 1 → p = r) :
    (∑ p ∈ S, (T.filter (fun q => q ∣ p + 1)).card) ≤ T.card := by
  let children (p : ℕ) := T.filter (fun q => q ∣ p + 1)
  have hdisj : (S : Set ℕ).PairwiseDisjoint children := by
    intro p hp r hr hne
    apply Finset.disjoint_left.mpr
    intro q hqp hqr
    obtain ⟨hq, hdiv⟩ := Finset.mem_filter.mp hqp
    exact hne (unique (hT hq) (hS hp) (hS hr) hdiv (Finset.mem_filter.mp hqr).2)
  change (∑ p ∈ S, (children p).card) ≤ T.card
  rw [← Finset.card_biUnion hdisj]
  apply Finset.card_le_card
  intro q hq
  obtain ⟨p, _, hchild⟩ := Finset.mem_biUnion.mp hq
  exact (Finset.mem_filter.mp hchild).1

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H1_R1.H1 := by
  classical
  rintro ⟨L, hL⟩ ⟨U, hU⟩
  refine ⟨2 * (L + 763) + U, ?_⟩
  intro a b f D ha heven hba hgap hf hD hbal
  have primes : ∀ p ∈ D, p.Prime := fun p hp => (hD p hp).1
  have hseed : (2 : ℕ) ^ a + 1 ≠ 0 := by positivity
  have doubled :
      (2 ^ a + 1) * 2 * (∏ p ∈ D, (p + 1)) = 2 ^ (b + 1) * 3 ^ f * (∏ p ∈ D, p) := by
    calc
      _ = 2 * ((2 ^ a + 1) * (∏ p ∈ D, (p + 1))) := by ac_rfl
      _ = _ := by rw [hbal, pow_succ]; ac_rfl
  have unique {q p r : ℕ} (hq : q ∈ D) (hp : p ∈ D) (hr : r ∈ D)
      (hqp : q ∣ p + 1) (hqr : q ∣ r + 1) : p = r := by
    by_contra hne
    have mass := Erdos1052SupplierMass.incoming_mass hseed (by decide : (2 : ℕ) ≠ 0)
      primes hq (hD q hq).2.1 (hD q hq).2.2 doubled
    have hpPos := (primes q hq).factorization_pos_of_dvd (Nat.succ_ne_zero p) hqp
    have hrPos := (primes q hq).factorization_pos_of_dvd (Nat.succ_ne_zero r) hqr
    have hrErase : r ∈ D.erase p := Finset.mem_erase.mpr ⟨Ne.symm hne, hr⟩
    have hrLe := Finset.single_le_sum (f := fun x => (x + 1).factorization q)
      (fun _ _ => Nat.zero_le _) hrErase
    have split := Finset.sum_erase_add D (fun x => (x + 1).factorization q) hp
    omega
  let good := D.filter (fun p => ¬ 3 ∣ p + 1)
  let bad := D.filter (fun p => 3 ∣ p + 1)
  have hgood : good ⊆ D := Finset.filter_subset _ _
  have hbad : bad ⊆ D := Finset.filter_subset _ _
  have badBound : bad.card ≤ 763 := calc
    bad.card = ∑ p ∈ bad, (1 : ℕ) := Finset.card_eq_sum_ones _
    _ ≤ ∑ p ∈ bad, (p + 1).factorization 3 := by
      apply Finset.sum_le_sum
      intro p hp
      exact Nat.succ_le_of_lt (Nat.prime_three.factorization_pos_of_dvd
        (Nat.succ_ne_zero p) (Finset.mem_filter.mp hp).2)
    _ ≤ ∑ p ∈ D, (p + 1).factorization 3 :=
      Finset.sum_le_sum_of_subset_of_nonneg hbad (fun _ _ _ => Nat.zero_le _)
    _ ≤ f := Erdos1052SupplierMass.total_three_mass_le hseed
      (by decide : (2 : ℕ) ≠ 0) hD doubled
    _ ≤ 763 := hf
  let children (p : ℕ) := good.filter (fun q => q ∣ p + 1)
  let leaves := good.filter (fun p => (children p).card = 0)
  let unary := good.filter (fun p => (children p).card = 1)
  let mersenne := D.filter (fun p => (p + 1).primeFactors ⊆ ({2} : Finset ℕ))
  let otherLeaves := leaves.filter (fun p => p ∉ mersenne)
  have hOther : otherLeaves ⊆ D :=
    (Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans hgood)
  have otherBound : otherLeaves.card ≤ bad.card := calc
    otherLeaves.card = ∑ p ∈ otherLeaves, (1 : ℕ) := Finset.card_eq_sum_ones _
    _ ≤ ∑ p ∈ otherLeaves, (bad.filter (fun q => q ∣ p + 1)).card := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hpLeaf, hpNotMersenne⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpGood, hpZero⟩ := Finset.mem_filter.mp hpLeaf
      have hpD := hgood hpGood
      have hnoThree := (Finset.mem_filter.mp hpGood).2
      have hex : ∃ q ∈ (p + 1).primeFactors, q ∉ ({2} : Finset ℕ) := by
        by_contra hn
        apply hpNotMersenne
        refine Finset.mem_filter.mpr ⟨hpD, ?_⟩
        intro q hq
        by_contra hq2
        exact hn ⟨q, hq, hq2⟩
      obtain ⟨q, hq, hqNotTwo⟩ := hex
      obtain ⟨hqPrime, hqDiv, _⟩ := Nat.mem_primeFactors.mp hq
      have hqTwo : q ≠ 2 := by simpa only [Finset.mem_singleton] using hqNotTwo
      have hqThree : q ≠ 3 := fun heq => hnoThree (heq ▸ hqDiv)
      have hqProd := hqDiv.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hpD)
      have hqD := Erdos1052SupplierMass.supplied_mem primes hqPrime hqTwo hqThree doubled
        (dvd_mul_of_dvd_right hqProd _)
      have hqBad : 3 ∣ q + 1 := by
        by_contra hnot
        have hqChild : q ∈ children p :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hqD, hnot⟩, hqDiv⟩
        have hpos := Finset.card_pos.mpr ⟨q, hqChild⟩
        exact (Nat.ne_of_gt hpos) hpZero
      have hqChild : q ∈ bad.filter (fun q => q ∣ p + 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hqD, hqBad⟩, hqDiv⟩
      exact Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨q, hqChild⟩)
    _ ≤ bad.card := sum_card_shiftDivisors_le hOther hbad @unique
  have leafCover : leaves ⊆ mersenne ∪ otherLeaves := by
    intro p hp
    by_cases hm : p ∈ mersenne
    · exact Finset.mem_union_left _ hm
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hm⟩)
  have coverBound := (Finset.card_le_card leafCover).trans (Finset.card_union_le _ _)
  have mersenneBound : mersenne.card ≤ L := hL a b f D ha heven hba hgap hf hD hbal
  have unaryBound : unary.card ≤ U := hU a b f D ha heven hba hgap hf hD hbal
  have edgeBound : (∑ p ∈ good, (children p).card) ≤ good.card :=
    sum_card_shiftDivisors_le hgood hgood @unique
  have degreeLower (p : ℕ) :
      2 ≤ (children p).card + (if (children p).card = 0 then 2 else 0) +
        (if (children p).card = 1 then 1 else 0) := by
    split_ifs <;> omega
  have degreeSum : good.card * 2 ≤ (∑ p ∈ good, (children p).card) +
      leaves.card * 2 + unary.card := by
    simpa only [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, Nat.mul_one, leaves, unary] using
      (Finset.sum_le_sum (s := good) (fun p _ => degreeLower p))
  change good.card ≤ 2 * (L + 763) + U
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H1_R1_H1_R1
