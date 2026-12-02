import OMAReductions.R_Erdos396_erdos_396_R12
import Mathlib

-- Reduction Erdos396.erdos_396.R12.H2.R1 of step Erdos396.erdos_396.R12.H2
-- Credit: @LiJiaHua1024

/-!
Reduces the upper-prime density step to Kummer carry divisibility and a deep-cutoff
carry-density witness (`d >= 128`, where the density multiplier equals `14`):
- `H1`: any base-`p` carry `p ^ j <= 2 * (n % p ^ j)` (`1 <= j`) forces `p` to divide
  the central binomial coefficient of `n`;
- `H2`: for each positive width `w`, there exists `d >= 128` such that arbitrarily large
  cutoffs `N` admit a subset `G` of `Finset.«range» N` with `(14 * w + 24) * N < 32 * 2 ^ (d - 1) * G.card`
  whose elements `n >= w` exhibit a base-`p` carry for every prime `p` with `N < p ^ d`
  dividing the descending factorial of `n` of length `w`.
-/

namespace OMA.R_Erdos396_erdos_396_R12_H2_R1

open Finset Filter
open scoped Classical Topology

/-- Kummer carry criterion: if a prime `p` has a carry at some position `j >= 1` when
doubling `n` in base `p`, then `p` divides `Nat.centralBinom n`. -/
def H1 : Prop :=
  ∀ p n j : ℕ, p.«Prime» → 1 ≤ j → p ^ j ≤ 2 * (n % p ^ j) → p ∣ n.centralBinom

/-- Deep-cutoff carry-density witness (`d >= 128`): for every `w > 0`, some exponent `d >= 128`
yields arbitrarily large `N` and subsets `G` of `Finset.«range» N` beating the `(14 * w + 24) / (32 * 2 ^ (d - 1))`
density threshold such that every large prime divisor `p` (`N < p ^ d`) of `n.descFactorial w`
produces a base-`p` carry in `2 * n`. -/
def H2 : Prop :=
  ∀ w : ℕ, 0 < w → ∃ d : ℕ, 128 ≤ d ∧ ∀ L : ℕ, ∃ N ≥ L,
    ∃ G : Finset ℕ, G ⊆ Finset.«range» N ∧
      (14 * w + 24) * N < 32 * 2 ^ (d - 1) * G.card ∧
      ∀ n ∈ G, w ≤ n ∧
        ∀ p : ℕ, p.«Prime» → N < p ^ d → p ∣ n.descFactorial w →
          ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R12.H2 := by
  intro h1 h2 w hw
  obtain ⟨d, hd, hL⟩ := h2 w hw
  refine ⟨d, le_trans (by decide : 5 ≤ 128) hd, fun L => ?_⟩
  obtain ⟨N, hN, G, hGN, hcard, hG⟩ := hL L
  refine ⟨N, hN, ?_⟩
  change ((if 128 ≤ d then 14 else 51) * w + 24) * N < _
  rw [if_pos hd]
  refine lt_of_lt_of_le hcard (Nat.mul_le_mul_left _ (Finset.card_le_card fun n hn => ?_))
  obtain ⟨hwn, hcarry⟩ := hG n hn
  exact Finset.mem_filter.«mpr» ⟨hGN hn, hwn, fun p hp hpd hpdvd => by
    obtain ⟨j, hj1, hjc⟩ := hcarry p hp hpd hpdvd
    exact h1 p n j hp hj1 hjc⟩

end OMA.R_Erdos396_erdos_396_R12_H2_R1
