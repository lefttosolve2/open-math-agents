import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R2_H3_R1_H2_R1

/-! Split the cofactor sieve at the logarithmic prime cutoff and discard the exceptional indices. -/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R2_H3_R1_H2_R1_H2_R1

open Finset

-- Up to the logarithmic cutoff, the exceptional cofactors have density zero.
def H1 : Prop :=
  ∀ k B M : ℕ, 2 * k + 2 ≤ B → k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ N : ℕ, ∀ T ≥ N, ∃ E : Finset ℕ, E.card ≤ T / B ∧
      ∀ t < T, ∀ i ≤ k, ∀ p a : ℕ, p.Prime → B < p → p ≤ Nat.log 2 T →
        M * (t + 1) - 1 - i = p * a → ¬ p ∣ Nat.choose (2 * a) a → t ∈ E

-- A lower bound for simultaneous avoidance of large prime obstructions.
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∀ N : ℕ, ∃ T ≥ N, ∃ S : Finset ℕ, S ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) + T / B < S.card ∧
      ∀ t ∈ S, ∀ i ≤ k, ∀ p a : ℕ, p.Prime → Nat.log 2 T < p →
        M * (t + 1) - 1 - i = p * a → p ∣ Nat.choose (2 * a) a

-- Kummer's carry criterion for doubling the cofactor.
lemma carry (p a : ℕ) (hp : p.Prime) (h : p ∣ Nat.choose (2 * a) a) :
    ∃ d : ℕ, 1 ≤ d ∧ p ^ d ≤ 2 * (a % p ^ d) := by
  rw [two_mul] at h
  have hpos := hp.factorization_pos_of_dvd (Nat.choose_pos (show a ≤ a + a by omega)).ne' h
  rw [Nat.factorization_choose' (n := a) (k := a) (b := Nat.log p (a + a) + 1)
    hp (by omega)] at hpos
  obtain ⟨d, hd⟩ := card_pos.mp hpos
  rw [mem_filter, mem_Ico] at hd
  exact ⟨d, hd.1.1, by omega⟩

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R2_H3_R1_H2_R1.H2 := by
  intro small large k
  obtain ⟨B, hB, hlarge⟩ := large k
  refine ⟨B, hB, ?_⟩
  intro M hM hs
  obtain ⟨N, hsmall⟩ := small k B M hB hM hs
  obtain ⟨T, hT, S, hS, hsize, hprime⟩ := hlarge M hM hs N
  obtain ⟨E, hE, hbad⟩ := hsmall T hT
  refine ⟨T, S \ E, fun t ht => hS (mem_sdiff.mp ht).1, ?_, ?_⟩
  · have h := Finset.le_card_sdiff E S
    omega
  · intro t ht i hi p a hp hBp heq
    obtain ⟨htS, htE⟩ := mem_sdiff.mp ht
    apply carry p a hp
    by_cases hcut : p ≤ Nat.log 2 T
    · by_contra h
      exact htE (hbad t (mem_range.mp (hS htS)) i hi p a hp hBp hcut heq h)
    · exact hprime t htS i hi p a hp (by omega) heq

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R2_H3_R1_H2_R1_H2_R1
