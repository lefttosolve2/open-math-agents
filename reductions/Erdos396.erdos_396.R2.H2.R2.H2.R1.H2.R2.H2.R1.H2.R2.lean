import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2_H2_R1

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R2

open Finset

-- Up to a logarithmic cutoff, digit strings supported in the lower half
-- occupy a vanishing proportion, even along a fixed progression.
def H1 : Prop :=
  ∀ M B : ℕ, 0 < M → 2 ≤ B → ∃ L : ℕ, ∀ T ≥ L,
    ∃ S : Finset ℕ, S ⊆ range T ∧ S.card ≤ T / B ∧
      ∀ t < T, ∀ p : ℕ, p.Prime → 2 < p → p ≤ Nat.log 2 T →
        (∀ a : ℕ, 2 * (((M * (t + 1) - 1) / p ^ a) % p) ≤ p) → t ∈ S

-- Count survivors of the moving large-prime sieve on arbitrarily long prefixes.
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∀ L : ℕ, ∃ T ≥ L, ∃ G : Finset ℕ, G ⊆ range T ∧
      T / B + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → Nat.log 2 T < p →
        (M * (t + 1) - 1) % p ≤ k →
        ∃ a : ℕ, p < 2 * (((M * (t + 1) - 1) / p ^ a) % p)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2_H2_R1.H2 := by
  intro hsmall hlarge k
  obtain ⟨B, hB, hk, h⟩ := hlarge k
  refine ⟨B, hB, hk, ?_⟩
  intro M hM hs
  obtain ⟨L, hL⟩ := hsmall M B (by omega) hB
  obtain ⟨T, hT, G, hG, hcount, hgood⟩ := h M hM hs L
  obtain ⟨S, hS, hsize, hcover⟩ := hL T hT
  refine ⟨T, (range T \ G) ∪ S, union_subset sdiff_subset hS, ?_, ?_⟩
  · have hu := card_union_le (range T \ G) S
    rw [card_sdiff_of_subset hG, card_range] at hu
    have hg := card_le_card hG
    rw [card_range] at hg
    omega
  · intro t ht p hp hBp hmod hd
    by_cases hc : p ≤ Nat.log 2 T
    · exact mem_union_right _ (hcover t ht p hp (by omega) hc hd)
    · apply mem_union_left
      refine mem_sdiff.mpr ⟨mem_range.mpr ht, ?_⟩
      intro hg
      obtain ⟨a, ha⟩ := hgood t hg p hp (by omega) hmod
      exact (Nat.not_lt_of_ge (hd a)) ha

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R2
