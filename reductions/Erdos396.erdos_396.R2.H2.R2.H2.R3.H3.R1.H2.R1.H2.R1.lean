import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R3_H3_R1_H2_R1

/-! Separate the primes at a logarithmic cutoff before counting surviving windows. -/
namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R3_H3_R1_H2_R1_H2_R1

open Finset

/-- Below the logarithmic cutoff, simultaneous divisibility fails on a
density-zero set. This estimate does not depend on the shifts. -/
def H1 : Prop :=
  ∀ M D : ℕ, 0 < M → 0 < D → ∃ L : ℕ, ∀ T ≥ L,
    ∃ E : Finset ℕ, E.card ≤ T / D ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → p ≤ Nat.log 2 T →
        p ∣ (M * (t + 1) - 1).centralBinom

/-- Count windows passing the carry test only for primes above a growing
cutoff, with a spare T / B indices for subsequent deletions. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∀ L : ℕ, ∃ T ≥ L, ∃ S : Finset ℕ, S ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) + T / B < S.card ∧
      ∀ t ∈ S, ∀ i ≤ k,
        let n := M * (t + 1) - 1
        ∀ p ∈ (n - i).primeFactors, Nat.log 2 T < p →
          ∃ j : ℕ, 0 < j ∧ p ^ j ≤ 2 * (n % p ^ j)

/-- A carry when doubling forces divisibility of the middle coefficient. -/
private lemma carry_dvd (n p j : ℕ) (hp : p.Prime) (hj : 0 < j)
    (hc : p ^ j ≤ 2 * (n % p ^ j)) : p ∣ n.centralBinom := by
  let b := Nat.log p (n + n) + j + 1
  have hb : Nat.log p (n + n) < b := by dsimp [b]; omega
  apply Nat.dvd_of_factorization_pos
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hb]
  apply Nat.ne_of_gt
  apply card_pos.mpr
  exact ⟨j, mem_filter.mpr ⟨mem_Ico.mpr ⟨hj, by dsimp [b]; omega⟩, by simpa [two_mul] using hc⟩⟩

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R3_H3_R1_H2_R1.H2 := by
  intro small large k
  obtain ⟨B, hB, hk, count⟩ := large k
  refine ⟨B, hB, hk, fun M hM hs => ?_⟩
  obtain ⟨L, bound⟩ := small M B (by omega) (by omega)
  obtain ⟨T, hT, S, hS, hcard, hits⟩ := count M hM hs L
  obtain ⟨E, hE, low⟩ := bound T hT
  refine ⟨T, S \ E, sdiff_subset.trans hS, ?_, ?_⟩
  · have h := Finset.le_card_sdiff E S
    omega
  · intro t ht i hi
    dsimp only
    intro p hp _
    obtain ⟨htS, htE⟩ := mem_sdiff.mp ht
    have prime := Nat.prime_of_mem_primeFactors hp
    by_cases h : p ≤ Nat.log 2 T
    · exact low t (mem_range.mp (hS htS)) htE p prime h
    · obtain ⟨j, hj, hc⟩ := hits t htS i hi p hp (by omega)
      exact carry_dvd _ p j prime hj hc

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R3_H3_R1_H2_R1_H2_R1
