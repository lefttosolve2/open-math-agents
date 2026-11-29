import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1

-- Reduction Erdos396.erdos_396.R3.H2.R3.H2.R3.H3.R1.H2.R2.H2.R1.H2.R1 of step Erdos396.erdos_396.R3.H2.R3.H2.R3.H3.R1.H2.R2.H2.R1.H2
-- Credit: @stoyanov-x

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, 8 ≤ k →
    ∃ B A : ℕ, k + 1 ≤ B ∧ k + 2 ≤ A ∧
      (∀ p : ℕ, p.Prime → (p ∣ A ↔ p ≤ B)) ∧
      (∀ p : ℕ, p.Prime → p ≤ k + 1 → p ^ (k + 1) ∣ A)

def H2 : Prop :=
  ∀ k B A : ℕ, 8 ≤ k → k + 1 ≤ B → k + 2 ≤ A →
    (∀ p : ℕ, p.Prime → (p ∣ A ↔ p ≤ B)) →
    (∀ p : ℕ, p.Prime → p ≤ k + 1 → p ^ (k + 1) ∣ A) →
    ∃ s T U : ℕ,
      A * T < (U + 1) ^ (s + 2) ∧
      ∃ G : Finset ℕ, G ⊆ range T ∧
        (k + 1) * (T / B ^ s / B + (U - B)) < G.card ∧
        ∀ u ∈ G,
          let n := A * (u + 1) - 1
          ∀ p : ℕ, p.Prime → B < p → p ≤ n →
            ∀ e ∈ Icc 1 (s + 1), n % p ^ e ≤ k →
              e ≤ ((Ico 1 (Nat.log p (2 * n) + 1)).filter
                fun j => p ^ j ≤ 2 * (n % p ^ j)).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.H2 := by
  rintro h1 h2 k hk
  obtain ⟨B, A, hB, hA, hfac, hpow⟩ := h1 k hk
  obtain ⟨s, T, U, hineq, G, hGsub, hcard, hcarry⟩ :=
    h2 k B A hk hB hA hfac hpow
  exact ⟨B, A, s, T, U, hB, hA, hfac, hpow, hineq, G, hGsub, hcard, hcarry⟩

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1_H2_R1
