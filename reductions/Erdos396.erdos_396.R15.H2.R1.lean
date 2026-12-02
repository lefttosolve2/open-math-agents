import OMAReductions.R_Erdos396_erdos_396_R15
import Mathlib

-- Reduction Erdos396.erdos_396.R15.H2.R1 of step Erdos396.erdos_396.R15.H2
-- Credit: @LiJiaHua1024

/-!
Splits `OMA.R_Erdos396_erdos_396_R15.H2` via Kummer base-`p` carry transfer into Catalan numbers:
- `H1`: if `p` is prime, `¬ p ∣ n + 1`, and there is a base-`p` doubling carry
  `p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1))`, then `p ∣ catalan n`.
- `H2`: dense progression witness `G ⊆ Finset.«range» T` where every prime `p ∣ n.choose (k + 1)`
  satisfies `¬ p ∣ n + 1` and exhibits a base-`p` doubling carry `p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1))`.
-/

namespace OMA.R_Erdos396_erdos_396_R15_H2_R1

open Finset

/-- Kummer base-`p` carry criterion for Catalan divisibility: if `p` is prime, `¬ p ∣ n + 1`, and
doubling `n` produces a base-`p` carry at scale `p ^ (r + 1)`, then `p ∣ catalan n`. -/
def H1 : Prop :=
  ∀ (n p : ℕ), p.«Prime» → ¬ p ∣ n + 1 →
    (∃ r : ℕ, p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1))) →
    p ∣ catalan n

/-- Dense progression witness with base-`p` doubling carries: outnumbering the square-sieve
exception bound `(k + 1) * (T / B + Nat.sqrt (M * T) + 1)`, every prime factor `p` of
`n.choose (k + 1)` is coprime to `n + 1` and carries at some scale `p ^ (r + 1)`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, k + 2 ≤ B ∧
    let M := ∏ q ∈ (Finset.Icc 1 B).filter Nat.«Prime», q ^ (k + 1)
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ Finset.«range» T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G,
        let n := M * (t + 1) - 1
        ∀ p : ℕ, p.«Prime» → p ∣ n.choose (k + 1) →
          ¬ p ∣ n + 1 ∧ ∃ r : ℕ, p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R15.H2 := by
  intro h1 h2 k
  obtain ⟨B, hB, T, G, hGT, hcard, hG⟩ := h2 k
  refine ⟨B, hB, T, G, hGT, hcard, fun t ht p hp hpdvd => ?_⟩
  obtain ⟨hndvd, hcarry⟩ := hG t ht p hp hpdvd
  exact h1 _ p hp hndvd hcarry

end OMA.R_Erdos396_erdos_396_R15_H2_R1
