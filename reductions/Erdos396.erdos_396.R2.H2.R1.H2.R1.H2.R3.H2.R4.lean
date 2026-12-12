import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R3

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R3_H2_R4

open Finset

/-- The first carry when doubling in base p starts at a digit at least p/2.
If the units digit is i, this locates the carry at the units or higher. -/
def H1 : Prop :=
  ∀ n p i : ℕ, p.Prime → i < p → i ≤ n → p ∣ n - i → p ∣ n.centralBinom →
    p ≤ 2 * i ∨ ∃ r : ℕ, 1 ≤ r ∧ p ≤ 2 * ((n / p ^ r) % p)

/-- Sieve for progressions on which every large prime factor of a shifted
term occurs in the middle binomial coefficient. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ i ≤ k, ∀ p : ℕ, p.Prime → B < p →
        p ∣ M * (t + 1) - 1 - i → p ∣ (M * (t + 1) - 1).centralBinom

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R3.H2 := by
  intro hcarry hsieve k
  obtain ⟨B, hB, hkB, h⟩ := hsieve k
  refine ⟨B, hB, hkB, fun M hM hfac => ?_⟩
  obtain ⟨T, G, hsub, hcard, hgood⟩ := h M hM hfac
  refine ⟨T, G, hsub, hcard, fun t ht p hp hBp _ i hi hd => ?_⟩
  have hle := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
  exact hcarry _ p i hp (by omega) (by omega) hd (hgood t ht i hi p hp hBp hd)

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R3_H2_R4
