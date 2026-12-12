import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2

namespace OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2_H2_R4

open Finset

-- Apply Legendre's formula to the factorials of n, n - m and 2 * n.
def H1 : Prop :=
  ∀ m n p : ℕ, m ≤ n → p.Prime →
    ((∑ i ∈ range m, padicValNat p (n - i)) ≤ (Nat.centralBinom n).factorization p ↔
      m + (p.digits (n - m)).sum + (p.digits (2 * n)).sum ≤ 3 * (p.digits n).sum)

-- Seek cofinal window lengths for which the three endpoint digit sums
-- satisfy the simultaneous inequalities in every prime base.
def H2 : Prop :=
  ∀ K : ℕ, ∃ k n : ℕ, K ≤ k ∧ k < n ∧ ∀ p : ℕ, p.Prime →
    k + 1 + (p.digits (n - (k + 1))).sum + (p.digits (2 * n)).sum ≤
      3 * (p.digits n).sum

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2.H2 := by
  intro hval hw K
  obtain ⟨k, n, hk, hn, hd⟩ := hw K
  refine ⟨k, hk, 0, n, hn, fun _ => 0, ?_, ?_⟩
  · intro p hp hp0
    have := hp.two_le
    omega
  · intro p hp _
    exact (hval (k + 1) n p hn hp).2 (hd p hp)

end OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2_H2_R4
