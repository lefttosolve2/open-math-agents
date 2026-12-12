import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1

/-! Count chain starts using prime multiplicity in the unitary divisor product. -/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1_H1_R3

-- Each odd prime power contributes at least two prime factors to the
-- product of successors. A composite half contributes one more.
def H1 : Prop :=
  ∀ (s : Finset ℕ) (e : ℕ → ℕ), (∀ p ∈ s, p.Prime ∧ 0 < e p) →
    2 * (s.filter (fun p => p ≠ 2)).card +
      (s.filter (fun p => p ≠ 2 ∧ ¬ ((1 + p ^ e p) / 2).Prime)).card ≤
    (∏ p ∈ s, (1 + p ^ e p)).primeFactorsList.length

-- Bound the excess of total prime multiplicity over twice the odd support.
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (2 * n).primeFactorsList.length ≤
      2 * (n.primeFactors.filter (fun p => p ≠ 2)).card + C

-- Repeated prime partners need only be counted in one residue class.
def H3 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun q => q % 3 = 1 ∧ 2 ≤ n.factorization q)).card ≤ D

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1.H1 := by
  rintro h ⟨C, hc⟩ ⟨D, hd⟩
  refine ⟨C + D, fun n hn => ?_⟩
  let A := n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ ((1 + p ^ n.factorization p) / 2).Prime)
  let Q := n.primeFactors.filter (fun q => q % 3 = 1 ∧ 2 ≤ n.factorization q)
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 1)
  let T := S.filter (fun p => ¬ ((p + 1) / 2).Prime ∨ 2 ≤ n.factorization ((p + 1) / 2))
  let U := T.filter (fun p => ((p + 1) / 2).Prime)
  have hcount := h n.primeFactors n.factorization fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors hp, Nat.pos_of_ne_zero
      (Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hp))⟩
  rw [OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn] at hcount
  have ha : A.card ≤ C := by
    have := hc n hn
    change 2 * _ + A.card ≤ (2 * n).primeFactorsList.length at hcount
    omega
  have hodd (p : ℕ) (hp : p ∈ T) : Odd p := by
    obtain ⟨hm, hne, _⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
    exact (Nat.prime_of_mem_primeFactors hm).odd_of_ne_two hne
  have hu : U.card ≤ Q.card := by
    apply Finset.card_le_card_of_injOn (fun p => (p + 1) / 2)
    · intro p hp
      obtain ⟨ht, hprime⟩ := Finset.mem_filter.mp hp
      obtain ⟨hs, hy⟩ := Finset.mem_filter.mp ht
      obtain ⟨_, _, _, hr⟩ := Finset.mem_filter.mp hs
      have he := hy.resolve_left (fun hneg => hneg hprime)
      have hm : (p + 1) / 2 ∈ n.factorization.support :=
        Finsupp.mem_support_iff.mpr (by omega)
      rw [Nat.support_factorization] at hm
      obtain ⟨k, hk⟩ := hodd p ht
      have hmod : ((p + 1) / 2) % 3 = 1 := by omega
      exact Finset.mem_filter.mpr ⟨hm, hmod, he⟩
    · intro p hp r hr hpr
      obtain ⟨k, hk⟩ := hodd p (Finset.mem_filter.mp hp).1
      obtain ⟨j, hj⟩ := hodd r (Finset.mem_filter.mp hr).1
      dsimp at hpr
      omega
  have hsub : T ⊆ A ∪ U := by
    intro p hp
    by_cases hq : ((p + 1) / 2).Prime
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hq⟩)
    · obtain ⟨hm, hne, he, _⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨hm, hne, by simpa only [he, pow_one, Nat.add_comm 1 p] using hq⟩)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le A U).trans
    (Nat.add_le_add ha (hu.trans (hd n hn))))

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1_H1_R3
