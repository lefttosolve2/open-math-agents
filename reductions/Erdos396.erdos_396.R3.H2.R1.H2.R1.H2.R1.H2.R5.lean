import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R1

-- Reduction Erdos396.erdos_396.R3.H2.R1.H2.R1.H2.R1.H2.R5 of step Erdos396.erdos_396.R3.H2.R1.H2.R1.H2.R1.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R1_H2_R5

open Finset

-- Count each prime power once for every multiple in the window.
def H1 : Prop :=
  ∀ n k p : ℕ, k < n → p.Prime →
    ∑ i ∈ range (k + 1), padicValNat p (n - i) =
      (∑ j ∈ Ico 1 (n + 1), ((k + 1) / p ^ j +
        if n % p ^ j < (k + 1) % p ^ j then 1 else 0))

-- The witness criterion expressed entirely by quotients and residues.
def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ B n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ B → p ^ (∑ j ∈ Ico 1 (n + 1), ((k + 1) / p ^ j +
        if n % p ^ j < (k + 1) % p ^ j then 1 else 0)) ∣ n + 1) ∧
    (∀ p : ℕ, p.Prime → B < p → p ≤ n →
      (∑ j ∈ Ico 1 (n + 1), ((k + 1) / p ^ j +
        if n % p ^ j < (k + 1) % p ^ j then 1 else 0)) ≤
        ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R1.H2 := by
  intro count witnesses K
  obtain ⟨k, hk, B, n, hkn, hs, hl⟩ := witnesses K
  refine ⟨k, hk, B, n, hkn, fun p => ∑ i ∈ range (k + 1), padicValNat p (n - i), ?_, ?_⟩
  · intro p hp hB
    refine ⟨?_, le_rfl⟩
    change p ^ (∑ i ∈ range (k + 1), padicValNat p (n - i)) ∣ n + 1
    rw [count n k p hkn hp]
    exact hs p hp hB
  · intro p hp hB hn
    rw [count n k p hkn hp]
    exact hl p hp hB hn

end OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R1_H2_R5
