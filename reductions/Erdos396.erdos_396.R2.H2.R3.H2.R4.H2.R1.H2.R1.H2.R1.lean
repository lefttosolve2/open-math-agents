import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1_H2_R1

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1_H2_R1_H2_R1

open Finset

-- Deleting the union of the exceptional events from a candidate set
-- gives a lower bound for the full inclusion-exclusion sum.
def H1 : Prop := by
  classical
  exact ∀ (U P Q G : Finset ℕ) (E : ℕ → Finset ℕ), G ⊆ U →
    (∀ t ∈ G, ∀ p ∈ P, p ∉ Q → t ∉ E p) →
    (G.card : ℤ) - ((Q.biUnion E).card : ℤ) ≤
      ∑ S ∈ P.powerset, (-1 : ℤ) ^ S.card *
        ((U.filter fun t => ∀ p ∈ S, t ∈ E p).card : ℤ)

-- The carry-free indices for the small primes have density zero.
def H2 : Prop := by
  classical
  exact ∀ k B M : ℕ, 2 * k + 2 ≤ B → k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ N : ℕ, ∀ T ≥ N,
      let Q := (range (Nat.log 2 T + 1)).filter fun p => p.Prime ∧ B < p
      let E := fun p => (range T).filter fun t =>
        (∃ i ≤ k, p ∣ M * (t + 1) - 1 - i) ∧
        ∀ j : ℕ, 2 ≤ j → 2 * ((M * (t + 1) - 1) % p ^ j) < p ^ j
      (Q.biUnion E).card ≤ T / B

-- Only primes beyond the logarithmic cutoff enter this density estimate.
def H3 : Prop := by
  classical
  exact ∀ k : ℕ, ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∀ N : ℕ, ∃ T ≥ N, ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) + T / B < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → Nat.log 2 T < p →
        (∃ i ≤ k, p ∣ M * (t + 1) - 1 - i) →
        ∃ j : ℕ, 2 ≤ j ∧ p ^ j ≤ 2 * ((M * (t + 1) - 1) % p ^ j)

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1_H2_R1.H2 := by
  classical
  intro delete small large k
  obtain ⟨B, hk, hB⟩ := large k
  refine ⟨B, hk, ?_⟩
  intro M hM hs
  obtain ⟨N, hN⟩ := small k B M hk hM hs
  obtain ⟨T, hT, G, hG, hcard, hcarry⟩ := hB M hM hs N
  refine ⟨T, ?_⟩
  let Q := (range (Nat.log 2 T + 1)).filter fun p => p.Prime ∧ B < p
  let E := fun p => (range T).filter fun t =>
        (∃ i ≤ k, p ∣ M * (t + 1) - 1 - i) ∧
        ∀ j : ℕ, 2 ≤ j → 2 * ((M * (t + 1) - 1) % p ^ j) < p ^ j
  let P := (range (M * T + 1)).filter fun p => p.Prime ∧ B < p
  have hbad : (Q.biUnion E).card ≤ T / B := hN T hT
  have h := delete (range T) P Q G E hG (by
    intro t ht p hp hq he
    obtain ⟨_, hprime, hBp⟩ := mem_filter.mp hp
    have hlog : Nat.log 2 T < p := by
      by_contra! hle
      exact hq (mem_filter.mpr ⟨mem_range.mpr (by omega), hprime, hBp⟩)
    obtain ⟨_, hd, hnocarry⟩ := mem_filter.mp he
    obtain ⟨j, hj, hc⟩ := hcarry t ht p hprime hBp hlog hd
    exact (Nat.not_lt_of_ge hc) (hnocarry j hj))
  change _ < ∑ S ∈ P.powerset, (-1 : ℤ) ^ S.card *
    (((range T).filter fun t => ∀ p ∈ S, t ∈ E p).card : ℤ)
  omega

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1_H2_R1_H2_R1
