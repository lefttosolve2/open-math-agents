import OMAReductions.R_Erdos396_erdos_396_R4_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

namespace OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-- Uniform density for the large prime factors above a power cutoff. -/
def H1 : Prop :=
  ∀ L : ℕ, ∃ k ≥ L, ∃ D : ℕ, 0 < D ∧
    ∀ t M : ℕ, ∃ N ≥ M, ∃ S : Finset ℕ, S ⊆ Finset.range N ∧ N < D * S.card ∧
      ∀ a ∈ S, ∀ p q : ℕ, p.Prime → k < p → N < p ^ t →
        p * q ∈ Set.Ioc a (a + k + (k + 2).factorial ^ (2 * k + 2)) →
        ∃ j : ℕ, p ^ j ≤ 2 * (q % p ^ j)

/-- With a sufficiently small power cutoff, small prime factors with
carry-free cofactors contaminate an arbitrarily small fraction of windows. -/
def H2 : Prop :=
  ∀ W C : ℕ, ∃ t M : ℕ, ∀ N ≥ M, ∃ T : Finset ℕ, C * T.card ≤ N ∧
    ∀ a < N, ∀ p q : ℕ, p.Prime → p ^ t ≤ N → p * q ∈ Set.Ioc a (a + W) →
      (∀ j : ℕ, 2 * (q % p ^ j) < p ^ j) → a ∈ T

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro large small L
  obtain ⟨k, hk, D, hD, dense⟩ := large L
  refine ⟨k, hk, 2 * D, by omega, ?_⟩
  intro M
  let W := k + (k + 2).factorial ^ (2 * k + 2)
  obtain ⟨t, M₀, tail⟩ := small W (2 * D)
  obtain ⟨N, hN, S, hS, hs, good⟩ := dense t (max M M₀)
  obtain ⟨T, ht, bad⟩ := tail N (le_trans (le_max_right _ _) hN)
  refine ⟨N, le_trans (le_max_left _ _) hN, S \ T, Finset.Subset.trans Finset.sdiff_subset hS, ?_, ?_⟩
  · have hcard : S.card ≤ (S \ T).card + T.card := Finset.card_le_card_sdiff_add_card
    have hmul := Nat.mul_le_mul_left D hcard
    rw [Nat.mul_add] at hmul
    rw [Nat.mul_assoc] at ht ⊢
    omega
  · intro a ha p q hp hk' hm
    obtain ⟨haS, haT⟩ := Finset.mem_sdiff.mp ha
    by_cases h : N < p ^ t
    · exact good a haS p q hp hk' h hm
    · by_contra! hf
      exact haT (bad a (Finset.mem_range.mp (hS haS)) p q hp (by omega)
        (by simpa [W, Nat.add_assoc] using hm) hf)

end OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
