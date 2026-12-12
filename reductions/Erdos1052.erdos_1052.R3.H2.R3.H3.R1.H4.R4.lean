import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1_H4_R4

/-- The open uniform bound on the number of distinct prime divisors. -/
def H1 : Prop :=
  ∃ k : ℕ, ∀ n : ℕ, 0 < n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    n.primeFactors.card ≤ k

/-- Bounded-rank form of the fixed-rank finiteness theorem of Subbarao and Warren. -/
def H2 : Prop :=
  ∀ k : ℕ, {n : ℕ | 0 < n ∧
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n ∧
    n.primeFactors.card ≤ k}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1.H4 := by
  classical
  intro ⟨k, hk⟩ hfin
  let s := (hfin k).toFinset
  refine ⟨s.sup (fun m => m.factorization 2 + 1), ?_⟩
  intro n hn hprod _ hpart _ _
  have hmem : n ∈ s := (hfin k).mem_toFinset.mpr ⟨hn, hprod, hk n hn hprod⟩
  have hbound := Finset.le_sup (f := fun m : ℕ => m.factorization 2 + 1) hmem
  change n.factorization 2 + 1 ≤ s.sup (fun m => m.factorization 2 + 1) at hbound
  constructor <;> omega

end OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1_H4_R4
