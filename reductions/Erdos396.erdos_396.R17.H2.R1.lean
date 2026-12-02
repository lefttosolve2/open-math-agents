import OMAReductions.R_Erdos396_erdos_396_R17
import Mathlib

-- Reduction Erdos396.erdos_396.R17.H2.R1 of step Erdos396.erdos_396.R17.H2
-- Credit: @LiJiaHua1024

/-!
Reduces the sub-root prime divisibility requirement `p ∣ n.centralBinom` in
`OMA.R_Erdos396_erdos_396_R17.H2` to Kummer base-`p` digit carries:
- `H1`: for any prime `p` and `n, j : ℕ`, a base-`p` digit carry `p ≤ 2 * ((n / p ^ j) % p)`
  forces `p ∣ n.centralBinom`.
- `H2`: dense progression witness `G ⊆ Finset.«range» T` where every prime `p > B` dividing
  `n - i` (`i ≤ k`) satisfies `p ^ 2 ≤ 2 * (n - i)` and, in the sub-root regime `p ^ 2 ≤ n - i`,
  admits a base-`p` digit carry `∃ j : ℕ, p ≤ 2 * ((n / p ^ j) % p)`.
-/

namespace OMA.R_Erdos396_erdos_396_R17_H2_R1

open Finset
open scoped BigOperators

/-- Kummer base-`p` digit-carry criterion: if `p` is prime and `n` has a base-`p` digit at
position `j` satisfying `p ≤ 2 * ((n / p ^ j) % p)`, then `p ∣ n.centralBinom`. -/
def H1 : Prop :=
  ∀ (p n j : ℕ), p.«Prime» → p ≤ 2 * ((n / p ^ j) % p) → p ∣ n.centralBinom

/-- Sub-root localized Kummer-carry core along the extended primorial-power progression
`n = M * (t + 1) - 1`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 * k + 2 ≤ B ∧
    let M := ∏ q ∈ (Finset.Icc 1 B).filter Nat.«Prime», q ^ (k + 1)
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ Finset.«range» T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.«Prime» → B < p →
        let n := M * (t + 1) - 1
        ∀ i : ℕ, i ≤ k → p ∣ n - i →
          p ^ 2 ≤ 2 * (n - i) ∧ (p ^ 2 ≤ n - i → ∃ j : ℕ, p ≤ 2 * ((n / p ^ j) % p))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R17.H2 := by
  intro h1 h2 k
  obtain ⟨B, hB, T, G, hGT, hcard, hG⟩ := h2 k
  refine ⟨B, hB, T, G, hGT, hcard, ?_⟩
  intro t ht p hp hBp i hik hpdvd
  obtain ⟨h2ni, hcarry⟩ := hG t ht p hp hBp i hik hpdvd
  refine ⟨h2ni, ?_⟩
  intro hp2
  obtain ⟨j, hj⟩ := hcarry hp2
  exact h1 p _ j hp hj

end OMA.R_Erdos396_erdos_396_R17_H2_R1
