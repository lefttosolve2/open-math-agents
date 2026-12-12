import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R3_H3_R1

-- Reduction Erdos396.erdos_396.R2.H2.R2.H2.R3.H3.R1.H2.R3 of step Erdos396.erdos_396.R2.H2.R2.H2.R3.H3.R1.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R3_H3_R1_H2_R3


open Finset

/-- The divisibility direction of the carry criterion for doubling. -/
def H1 : Prop :=
  ∀ n p : ℕ, p.Prime → p ∣ n.centralBinom →
    ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j)

/-- Count progression indices at which every prime factor above the cutoff
of every shift occurs in the central binomial coefficient. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ i ≤ k,
        let n := M * (t + 1) - 1
        ∀ p ∈ (n - i).primeFactors, B < p → p ∣ n.centralBinom

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R3_H3_R1.H2 := by
  intro carry count k
  obtain ⟨B, hB, hk, h⟩ := count k
  refine ⟨B, hB, hk, fun M hM hs => ?_⟩
  obtain ⟨T, G, hG, hc, hd⟩ := h M hM hs
  refine ⟨T, range T \ G, sdiff_subset, ?_, ?_⟩
  · rw [card_sdiff_of_subset hG, card_range]
    have := card_le_card hG
    rw [card_range] at this
    omega
  · intro t ht he p hp hBp i hi hpi
    have htG : t ∈ G := by
      by_contra ha
      exact he (mem_sdiff.mpr ⟨mem_range.mpr ht, ha⟩)
    have hm : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right _ (by omega)
    apply carry _ p hp
    exact hd t htG i hi p (Nat.mem_primeFactors.mpr ⟨hp, hpi, by omega⟩) hBp

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R3_H3_R1_H2_R3
