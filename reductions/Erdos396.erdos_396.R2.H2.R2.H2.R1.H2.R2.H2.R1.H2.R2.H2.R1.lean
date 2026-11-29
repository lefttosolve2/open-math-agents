import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R2

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1

open Finset

-- For bounded digit depth, sieve only the primes whose D-th power
-- exceeds the endpoint. Keep a density margin for the omitted primes.
def H1 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ C : ℕ, 0 < C ∧ ∀ D : ℕ, ∀ L : ℕ, ∃ T ≥ L, ∃ A : Finset ℕ,
      A ⊆ range T ∧
      T / B + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) + T / C < A.card ∧
      ∀ t ∈ A, ∀ p : ℕ, p.Prime → Nat.log 2 T < p → M * T < p ^ D →
        (M * (t + 1) - 1) % p ≤ k →
        ∃ a : ℕ, p < 2 * (((M * (t + 1) - 1) / p ^ a) % p)

-- In the complementary range, count exceptional indices by the union
-- of lower-half digit events, with an arbitrarily small density budget.
def H2 : Prop :=
  ∀ k M C : ℕ, k + 1 < M → 0 < C → ∃ D L : ℕ, ∀ T ≥ L,
    ∃ E : Finset ℕ, E.card ≤ T / C ∧ ∀ t < T, ∀ p : ℕ,
      p.Prime → Nat.log 2 T < p → p ^ D ≤ M * T →
      (M * (t + 1) - 1) % p ≤ k →
      (∀ a : ℕ, 2 * (((M * (t + 1) - 1) / p ^ a) % p) ≤ p) → t ∈ E

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R2.H2 := by
  classical
  intro hshort htail k
  obtain ⟨B, hB, hk, h⟩ := hshort k
  refine ⟨B, hB, hk, ?_⟩
  intro M hM hs L
  obtain ⟨C, hC, hc⟩ := h M hM hs
  obtain ⟨D, N, hn⟩ := htail k M C hM hC
  obtain ⟨T, ht, A, ha, hcount, hgood⟩ := hc D (max L N)
  obtain ⟨E, he, hcover⟩ := hn T (le_trans (le_max_right _ _) ht)
  refine ⟨T, le_trans (le_max_left _ _) ht, A \ E, sdiff_subset.trans ha, ?_, ?_⟩
  · have hcard := Finset.card_le_card (show A ⊆ (A \ E) ∪ E by
      intro t htA
      by_cases hte : t ∈ E
      · exact mem_union_right _ hte
      · exact mem_union_left _ (mem_sdiff.mpr ⟨htA, hte⟩))
    have hu := card_union_le (A \ E) E
    omega
  · intro t htA p hp hlog hmod
    obtain ⟨hta, hte⟩ := mem_sdiff.mp htA
    by_cases hpow : M * T < p ^ D
    · exact hgood t hta p hp hlog hpow hmod
    · by_contra! hall
      exact hte (hcover t (mem_range.mp (ha hta)) p hp hlog (by omega) hmod hall)

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1
