import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2
import Mathlib

/-!
The block length is at least 6, so it is even or odd.
Each parity gets its own supply of carried blocks.
-/

open Finset

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2_H1_R3

private theorem mod2_cover (k : ℕ) : k % 2 = 0 ∨ k % 2 = 1 := by
  have hlt : k % 2 < 2 := Nat.mod_lt k (by decide)
  omega

/-- Even block lengths have a positive supply of carried blocks. -/
def H1 : Prop :=
  ∀ k : ℕ, 6 ≤ k → k % 2 = 0 → ∃ y : ℕ, k + 1 ≤ y ∧ ∀ B : ℕ, ∃ X ≥ B, ∃ s : Finset ℕ,
    s ⊆ range X ∧ 2 * (k + 1) * X < y * s.card ∧
    ∀ t ∈ s, let n := y.factorial ^ 2 * (t + 1) - 1
             ∀ p : ℕ, p.Prime → k < p → ∀ i ≤ k, p ∣ n - i →
               ∃ j ∈ Icc 1 (Nat.log p (2 * n)), 2 * (n / p ^ j) < (2 * n) / p ^ j

/-- Odd block lengths have a positive supply of carried blocks. -/
def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k → k % 2 = 1 → ∃ y : ℕ, k + 1 ≤ y ∧ ∀ B : ℕ, ∃ X ≥ B, ∃ s : Finset ℕ,
    s ⊆ range X ∧ 2 * (k + 1) * X < y * s.card ∧
    ∀ t ∈ s, let n := y.factorial ^ 2 * (t + 1) - 1
             ∀ p : ℕ, p.Prime → k < p → ∀ i ≤ k, p ∣ n - i →
               ∃ j ∈ Icc 1 (Nat.log p (2 * n)), 2 * (n / p ^ j) < (2 * n) / p ^ j

theorem main : H1 → H2 →
    OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2.H1 := by
  intro hEven hOdd k hk
  rcases mod2_cover k with h | h
  · exact hEven k hk h
  · exact hOdd k hk h

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2_H1_R3
