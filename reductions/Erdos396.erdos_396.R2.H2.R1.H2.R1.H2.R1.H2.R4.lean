import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R1

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R1_H2_R4

open Finset
open scoped Classical

/-- The cofactors with no carry are precisely the base changes from the
half-sized alphabet. The code is bounded by the cofactor itself. -/
def H1 : Prop :=
  ∀ (p c : ℕ) (_ : 2 < p),
    (∀ r : ℕ, 2 * ((c / p ^ r) % p) < p) ↔
    ∃ m ≤ c, Nat.ofDigits p (((p + 1) / 2).digits m) = c

/-- Count indices covered by shifted multiples of the encoded cofactors.
The filter counts an index just once, even if several primes cover it. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) → ∃ T : ℕ,
      let E := (range T).filter fun t =>
        ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ B < p ∧ 2 * i < p ∧
          ∃ m ≤ (M * (t + 1) - 1 - i) / p,
            p * Nat.ofDigits p (((p + 1) / 2).digits m) = M * (t + 1) - 1 - i
      E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro encode sieve k
  obtain ⟨B, hB, hk, hs⟩ := sieve k
  refine ⟨B, hB, hk, ?_⟩
  intro M hM hpr
  obtain ⟨T, hT⟩ := hs M hM hpr
  let E := (range T).filter fun t =>
    ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ B < p ∧ 2 * i < p ∧
      ∃ m ≤ (M * (t + 1) - 1 - i) / p,
        p * Nat.ofDigits p (((p + 1) / 2).digits m) = M * (t + 1) - 1 - i
  change E.card + _ < T at hT
  refine ⟨T, range T \ E, sdiff_subset, ?_, ?_⟩
  · have hsub : E ⊆ range T := filter_subset _ _
    rw [card_sdiff_of_subset hsub, card_range]
    omega
  · intro t ht p hp hBp i hi hd
    obtain ⟨htT, htE⟩ := mem_sdiff.mp ht
    by_contra! h
    obtain ⟨m, hm, he⟩ := (encode p _ (by omega)).mp h.2
    apply htE
    apply mem_filter.mpr
    refine ⟨htT, i, hi, p, hp, hBp, h.1, m, hm, ?_⟩
    rw [he, Nat.mul_div_cancel' hd]

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R1_H2_R4
