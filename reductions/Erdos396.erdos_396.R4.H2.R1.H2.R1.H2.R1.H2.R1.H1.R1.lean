import OMAReductions.R_Erdos396_erdos_396_R4_H2_R1_H2_R1_H2_R1_H2_R1

namespace OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-- Positive upper density of windows where doubling each prime cofactor
produces a carry at some base-p place. -/
def H1 : Prop :=
  ∀ L : ℕ, ∃ k ≥ L, ∃ D : ℕ, 0 < D ∧
    ∀ M : ℕ, ∃ N ≥ M, ∃ S : Finset ℕ, S ⊆ Finset.range N ∧ N < D * S.card ∧
      ∀ a ∈ S, ∀ p q : ℕ, p.Prime → k < p →
        p * q ∈ Set.Ioc a (a + k + (k + 2).factorial ^ (2 * k + 2)) →
        ∃ j : ℕ, p ^ j ≤ 2 * (q % p ^ j)

/-- A carry across a prime-power boundary contributes to the valuation
of the central binomial coefficient. -/
def H2 : Prop :=
  ∀ p q j : ℕ, p.Prime → p ^ j ≤ 2 * (q % p ^ j) →
    0 < q.centralBinom.factorization p

/-- For bounded primes, windows hitting a valuation-dependent multiple
have density zero. -/
def H3 : Prop :=
  ∀ B W C : ℕ, ∃ M : ℕ, ∀ N ≥ M, ∃ T : Finset ℕ, C * T.card ≤ N ∧
    ∀ a < N, ∀ p q : ℕ, p.Prime → p ≤ B →
      p ^ (q.centralBinom.factorization p + 1) * q ∈ Set.Ioc a (a + W) → a ∈ T

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro windows carry exceptional L
  obtain ⟨k, hk, D, hD, dense⟩ := windows L
  refine ⟨k, hk, 2 * D, by omega, ?_⟩
  intro B M
  let W := k + (k + 2).factorial ^ (2 * k + 2)
  obtain ⟨M₀, tail⟩ := exceptional B W (2 * D)
  obtain ⟨N, hN, S, hS, hs, good⟩ := dense (max M M₀)
  obtain ⟨T, ht, bad⟩ := tail N (le_trans (le_max_right _ _) hN)
  refine ⟨N, le_trans (le_max_left _ _) hN, S \ T, Finset.Subset.trans Finset.sdiff_subset hS, ?_, ?_⟩
  · have hcard : S.card ≤ (S \ T).card + T.card := Finset.card_le_card_sdiff_add_card
    have hmul := Nat.mul_le_mul_left D hcard
    rw [Nat.mul_add] at hmul
    rw [Nat.mul_assoc] at ht ⊢
    omega
  · intro a ha p q hp hkp hm
    obtain ⟨haS, haT⟩ := Finset.mem_sdiff.mp ha
    constructor
    · by_contra! h
      exact haT (bad a (Finset.mem_range.mp (hS haS)) p q hp h
        (by simpa [W, Nat.add_assoc] using hm))
    · by_contra! h
      have hz : q.centralBinom.factorization p = 0 := by omega
      rw [hz] at hm
      simp only [Nat.zero_add, pow_one] at hm
      obtain ⟨j, hj⟩ := good a haS p q hp hkp hm
      exact (Nat.not_lt_of_ge h) (carry p q j hp hj)

end OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
