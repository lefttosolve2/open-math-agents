import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

open Finset

def H1 : Prop :=
  ∃ M K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ q : ℕ, M + 2 < q →
    ∃ A : Finset ℕ, A.card ≤ K ∧
      ∀ p ∈ n.primeFactors, p % q = 1 → ∃ a ∈ A, a ≤ p ∧ p < 2 * a

def H2 : Prop :=
  ∃ M L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ q : ℕ, M + 2 < q →
    ∀ a : ℕ, (n.primeFactors.filter (fun p => p % q = 1 ∧ a ≤ p ∧ p < 2 * a)).card ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2.H2 := by
  classical
  rintro ⟨M, K, cover⟩ ⟨N, L, localBound⟩
  refine ⟨max M N, K * L, ?_⟩
  intro n hn four q hq
  obtain ⟨A, hA, hc⟩ := cover n hn four q (by omega)
  let block := fun a : ℕ => n.primeFactors.filter (fun p => p % q = 1 ∧ a ≤ p ∧ p < 2 * a)
  have sub : n.primeFactors.filter (fun p => p % q = 1) ⊆ A.biUnion block := by
    intro p hp
    obtain ⟨hpn, hr⟩ := mem_filter.mp hp
    obtain ⟨a, ha, hi⟩ := hc p hpn hr
    exact mem_biUnion.mpr ⟨a, ha, mem_filter.mpr ⟨hpn, hr, hi⟩⟩
  calc
    _ ≤ (A.biUnion block).card := card_le_card sub
    _ ≤ ∑ a ∈ A, (block a).card := card_biUnion_le
    _ ≤ ∑ _a ∈ A, L := sum_le_sum fun a _ => localBound n hn four q (by omega) a
    _ = A.card * L := by simp
    _ ≤ K * L := Nat.mul_le_mul_right L hA

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1
