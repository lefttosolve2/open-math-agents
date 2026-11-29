import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R2

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R2_H3_R1

open scoped BigOperators

-- A union bound on the relative losses (s+3)/(z+1) gives this cutoff.
def H1 : Prop :=
  ∀ S : Finset ℕ,
    2101 * (∏ z ∈ S, (z - (S.card + 2))) < 2097 * (∏ z ∈ S, (z + 1)) →
    ∃ p ∈ S, p ≤ 526 * S.card * (S.card + 3)

-- For large supports the least repeated odd prime must escape the cutoff.
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z) → K < S.card →
    ∀ p ∈ S, 526 * S.card * (S.card + 3) < p

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R2.H3 := by
  intro hcut hgrowth
  obtain ⟨K, hK⟩ := hgrowth
  refine ⟨K, ?_⟩
  intro n hn hsq S hS hlo hprod
  obtain ⟨p, hp, hbound⟩ := hcut S hprod
  by_contra! hlarge
  exact (Nat.not_lt_of_ge hbound) (hK n hn hsq S hS hlo hlarge p hp)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R2_H3_R1
