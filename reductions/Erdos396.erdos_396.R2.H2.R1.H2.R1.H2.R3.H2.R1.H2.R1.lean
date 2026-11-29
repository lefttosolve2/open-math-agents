import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R3_H2_R1

/-! A positive upper density survives removal of the exceptions at finitely many primes. -/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R3_H2_R1_H2_R1

open Finset

/-- Uniform positive upper density after discarding an initial segment of primes.
The cutoff may depend on the progression. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ D : ℕ, 0 < D ∧ ∀ M : ℕ, k + 1 < M →
    ∃ C : ℕ, ∀ L : ℕ, ∃ T ≥ L, ∃ A : Finset ℕ,
      A ⊆ range T ∧ T ≤ D * A.card ∧
      ∀ t ∈ A, ∀ i ≤ k, ∀ p : ℕ, p.Prime → C < p →
        p ∣ M * (t + 1) - 1 - i → p ∣ (M * (t + 1) - 1).centralBinom

/-- Along a fixed progression, failure of divisibility by any of finitely
many primes has density zero. -/
def H2 : Prop :=
  ∀ M C q : ℕ, 0 < M → 0 < q → ∃ L : ℕ, ∀ T ≥ L,
    ∃ E : Finset ℕ, q * E.card ≤ T ∧
      ∀ t ∈ range T, t ∉ E → ∀ p ≤ C, Nat.Prime p →
        p ∣ (M * (t + 1) - 1).centralBinom

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R3_H2_R1.H2 := by
  classical
  intro htail hfinite k
  obtain ⟨D, hD, hdens⟩ := htail k
  let B := 8 * D * (k + 1)
  have hB : 0 < B := by dsimp [B]; positivity
  have hBk : 8 * (k + 1) ≤ B := by
    dsimp [B]
    gcongr
    omega
  refine ⟨B, by omega, by omega, ?_⟩
  intro M hM _
  obtain ⟨C, hC⟩ := hdens M hM
  obtain ⟨L, hL⟩ := hfinite M C (2 * D) (by omega) (by omega)
  obtain ⟨T, hT, A, hA, ha, hgood⟩ := hC (max L (M * B ^ 2 + B))
  have htL : L ≤ T := le_trans (le_max_left _ _) hT
  have htB : M * B ^ 2 + B ≤ T := le_trans (le_max_right _ _) hT
  obtain ⟨E, he, hE⟩ := hL T htL
  refine ⟨T, A \ E, (sdiff_subset).trans hA, ?_, ?_⟩
  · have hcard := Finset.le_card_sdiff E A
    have hhalf : T ≤ 2 * D * (A \ E).card := by
      have hsum : A.card ≤ (A \ E).card + E.card := by omega
      have := Nat.mul_le_mul_left (2 * D) hsum
      nlinarith only [this, ha, he]
    have hs := Nat.sqrt_le' (M * T)
    have hsq : (B * Nat.sqrt (M * T)) ^ 2 ≤ T ^ 2 := calc
      _ = B ^ 2 * Nat.sqrt (M * T) ^ 2 := by ring
      _ ≤ B ^ 2 * (M * T) := Nat.mul_le_mul_left _ hs
      _ = (M * B ^ 2) * T := by ring
      _ ≤ T * T := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
    have hroot : B * Nat.sqrt (M * T) ≤ T := by nlinarith only [hsq]
    have hdiv := Nat.div_mul_le_self T B
    have hbudget : B * (T / B + Nat.sqrt (M * T) + 1) ≤ 3 * T := by
      nlinarith only [hdiv, hroot, show B ≤ T by omega]
    apply Nat.lt_of_mul_lt_mul_left (a := 8 * D)
    rw [← mul_assoc]
    change B * _ < _
    nlinarith only [hbudget, hhalf, show 0 < T by omega]
  · intro t ht i hi p hp _ hdiv
    obtain ⟨ha, he⟩ := mem_sdiff.mp ht
    by_cases hc : p ≤ C
    · exact hE t (hA ha) he p hc hp
    · exact hgood t ha i hi p hp (by omega) hdiv

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R3_H2_R1_H2_R1
