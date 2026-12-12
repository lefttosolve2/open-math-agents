import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R3

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R3_H2_R4

-- Kummer's criterion applied to the addition of q to itself.
def H1 : Prop :=
  ∀ p q : ℕ, p.Prime → p ∣ Nat.choose (2 * q) q →
    ∃ r : ℕ, p ≤ 2 * ((q / p ^ r) % p)

-- Count indices where every relevant cofactor passes the binomial divisibility test.
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ 2 * k ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ Finset.range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ i : ℕ, i ≤ k → ∀ p : ℕ, p.Prime → B < p →
        p ∣ M * (t + 1) - 1 - i →
        let q := (M * (t + 1) - 1 - i) / p
        p ∣ Nat.choose (2 * q) q

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R3.H2 := by
  intro carry count k
  obtain ⟨B, hB, h2k, hk, hcount⟩ := count k
  refine ⟨B, hB, h2k, hk, ?_⟩
  intro M hM hsmooth
  obtain ⟨T, G, hG, hcard, hgood⟩ := hcount M hM hsmooth
  refine ⟨T, Finset.range T \ G, Finset.sdiff_subset, ?_, ?_⟩
  · have hle := Finset.card_le_card hG
    simp only [Finset.card_range] at hle
    rw [Finset.card_sdiff_of_subset hG, Finset.card_range]
    omega
  · intro t ht hE p hp hBp i hi hdvd
    have htG : t ∈ G := by
      by_contra h
      exact hE (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr ht, h⟩)
    exact carry p _ hp (hgood t htG i hi p hp hBp hdvd)

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R3_H2_R4
