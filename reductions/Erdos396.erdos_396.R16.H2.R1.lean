import OMAReductions.R_Erdos396_erdos_396_R16
import Mathlib

-- Reduction Erdos396.erdos_396.R16.H2.R1 of step Erdos396.erdos_396.R16.H2
-- Credit: @LiJiaHua1024

/-!
Splits the reflection-defect divisibility core along the shifted-binomial
absorption transfer:
- `H1`: along the primorial-power progression `n = M * (t + 1) - 1` with
  `2 * k + 2 ≤ B`, any prime `p > B` dividing both `n.descFactorial (k + 1)`
  and `n.centralBinom` also divides `n.centralBinom - (2 * n).choose (n + k + 1)`;
- `H2`: dense progression witness `G ⊆ Finset.«range» T` where every prime
  `p > B` dividing `n.descFactorial (k + 1)` divides `n.centralBinom`.
-/

namespace OMA.R_Erdos396_erdos_396_R16_H2_R1

open Finset
open scoped BigOperators

/-- Shifted-binomial absorption transfer along the primorial-power progression:
for `2 * k + 2 ≤ B < p`, divisibility of `n.descFactorial (k + 1)` and
`n.centralBinom` by `p` implies `p ∣ n.centralBinom - (2 * n).choose (n + k + 1)`. -/
def H1 : Prop :=
  ∀ k B t p : ℕ, 2 * k + 2 ≤ B → p.«Prime» → B < p →
    let M := ∏ q ∈ (Finset.Icc 1 B).filter Nat.«Prime», q ^ (k + 1)
    let n := M * (t + 1) - 1
    p ∣ n.descFactorial (k + 1) →
    p ∣ n.centralBinom →
    p ∣ n.centralBinom - (2 * n).choose (n + k + 1)

/-- Dense primorial-power progression core for central-binomial divisibility by
primes `p > B` dividing `n.descFactorial (k + 1)`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 * k + 2 ≤ B ∧
    let M := ∏ q ∈ (Finset.Icc 1 B).filter Nat.«Prime», q ^ (k + 1)
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ Finset.«range» T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.«Prime» → B < p →
        let n := M * (t + 1) - 1
        p ∣ n.descFactorial (k + 1) →
          p ∣ n.centralBinom

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R16.H2 := by
  intro h1 h2 k
  obtain ⟨B, hB, T, G, hGT, hcard, hG⟩ := h2 k
  exact ⟨B, hB, T, G, hGT, hcard, fun t ht p hp hBp hpdvd =>
    h1 k B t p hB hp hBp hpdvd (hG t ht p hp hBp hpdvd)⟩

end OMA.R_Erdos396_erdos_396_R16_H2_R1
