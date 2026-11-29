import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1
import Mathlib

/-!
# Erdős 396, step `R2.H2.R3.H2.R3.H2.R1.H2`: one Kummer carry suffices

The step asks, on a `B`-smooth progression `n = M * (t + 1) - 1`, for many `t` such that every
prime `p > B` dividing some `n - i` (`i ≤ k`) divides `C(2n, n)`.

* `H1` (a lemma, proved in a companion pull request; Kummer's theorem, one direction): if for a
  prime `p` some `j ≥ 1` gives a carry `p ^ j ≤ 2 * (n % p ^ j)` when `n` is added to itself in
  base `p`, then `p ∣ C(2n, n)`.
* `H2` (the remaining core): the same sieve asking, at every such prime, for one carry position
  `j ≥ 1` with `p ^ j ≤ 2 * (n % p ^ j)`.

By Kummer's theorem the two conditions are equivalent; `main` uses the direction `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R1

open Finset

/-- A single base-`p` carry in `n + n` makes `p` divide the central binomial coefficient. -/
def H1 : Prop :=
  ∀ n p j : ℕ, p.Prime → 1 ≤ j → p ^ j ≤ 2 * (n % p ^ j) → p ∣ Nat.centralBinom n

/-- The sieve asking for one base-`p` carry of `n + n` at each large prime. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
          ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * ((M * (t + 1) - 1) % p ^ j)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1.H2 := by
  intro h1 h2 k
  obtain ⟨B, hkB, h⟩ := h2 k
  refine ⟨B, hkB, fun M hM hsmooth => ?_⟩
  obtain ⟨T, G, hGT, hcard, hG⟩ := h M hM hsmooth
  refine ⟨T, G, hGT, hcard, fun t ht p hp hBp i hik hdvd => ?_⟩
  obtain ⟨j, hj, hc⟩ := hG t ht p hp hBp i hik hdvd
  exact h1 _ p j hp hj hc

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R1
