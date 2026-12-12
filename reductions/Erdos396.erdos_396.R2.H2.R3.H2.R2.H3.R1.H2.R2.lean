import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R2_H3_R1

-- Reduction Erdos396.erdos_396.R2.H2.R3.H2.R2.H3.R1.H2.R2 of step Erdos396.erdos_396.R2.H2.R3.H2.R2.H3.R1.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R2_H3_R1_H2_R2

open Finset

-- Lift an upper-half residue of the cofactor through its low base-p digit.
def H1 : Prop :=
  ∀ p a i d : ℕ, i < p → p ^ d ≤ 2 * (a % p ^ d) →
    p ^ (d + 1) ≤ 2 * ((p * a + i) % p ^ (d + 1))

-- Sieve for upper-half residues after removing the forced low digit.
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ i ≤ k, ∀ p a : ℕ, p.Prime → B < p →
        M * (t + 1) - 1 - i = p * a →
        ∃ d : ℕ, 1 ≤ d ∧ p ^ d ≤ 2 * (a % p ^ d)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R2_H3_R1.H2 := by
  intro lift sieve k
  obtain ⟨B, hB, h⟩ := sieve k
  refine ⟨B, hB, ?_⟩
  intro M hM hs
  obtain ⟨T, G, hG, hc, hres⟩ := h M hM hs
  refine ⟨T, G, hG, hc, ?_⟩
  intro t ht p hp hBp i hi hd
  obtain ⟨a, ha⟩ := hd
  obtain ⟨d, hd, hr⟩ := hres t ht i hi p a hp hBp ha
  have hMt : M ≤ M * (t + 1) := by rw [Nat.mul_succ]; omega
  have heq : M * (t + 1) - 1 = p * a + i := by omega
  exact ⟨d + 1, by omega, heq ▸ lift p a i d (by omega) hr⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R2_H3_R1_H2_R2
