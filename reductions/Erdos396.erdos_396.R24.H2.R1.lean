import OMAReductions.R_Erdos396_erdos_396_R24
import Mathlib

-- Reduction Erdos396.erdos_396.R24.H2.R1 of step Erdos396.erdos_396.R24.H2
-- Credit: @LiJiaHua1024

/-!
Splits the Mersenne-progression odd-prime divisibility core across prime scales
`p <= k`, `k < p <= n`, and `n < p`:
- `H1`: for every `k < n` and prime `p`, `(n.descFactorial (k + 1)).factorization p`
  vanishes when `n < p`, and when `k < p` at most one consecutive term `n - i`
  (`i <= k`) is divisible by `p`, so per-factor bounds
  `(n - i).factorization p <= (n.centralBinom).factorization p` imply the
  falling-factorial valuation bound;
- `H2`: Mersenne-progression witness `2 ^ (k + 1) ∣ n + 1` satisfying full
  falling-factorial valuation bounds for odd primes `p <= k` and single-factor
  bounds for odd primes `k < p <= n`.
-/

namespace OMA.R_Erdos396_erdos_396_R24_H2_R1

open Finset
open scoped BigOperators

/-- Large-prime falling-factorial valuation transfer: for `k < n` and prime `p`,
`(n.descFactorial (k + 1)).factorization p = 0` whenever `n < p`, and whenever
`k < p` the single-factor bounds `(n - i).factorization p <= (n.centralBinom).factorization p`
for all `i <= k` imply `(n.descFactorial (k + 1)).factorization p <= (n.centralBinom).factorization p`. -/
def H1 : Prop :=
  (∀ k n p : ℕ, k < n → p.«Prime» → n < p →
    (n.descFactorial (k + 1)).factorization p = 0) ∧
  (∀ k n p : ℕ, k < n → p.«Prime» → k < p →
    (∀ i : ℕ, i ≤ k →
      (n - i).factorization p ≤ (n.centralBinom).factorization p) →
    (n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p)

/-- Mersenne-progression odd-prime core split into small odd primes `p <= k`
and single-factor medium odd primes `k < p <= n`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ,
    k < n ∧
    2 ^ (k + 1) ∣ n + 1 ∧
    (∀ p : ℕ, p.«Prime» → p ≠ 2 → p ≤ k →
      (n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p) ∧
    (∀ p : ℕ, p.«Prime» → p ≠ 2 → k < p → p ≤ n →
      ∀ i : ℕ, i ≤ k →
        (n - i).factorization p ≤ (n.centralBinom).factorization p)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R24.H2 := by
  dsimp only [H1, H2, OMA.R_Erdos396_erdos_396_R24.H2]
  rintro ⟨h_gt_n, h_gt_k⟩ h2 k
  obtain ⟨n, hkn, hmers, hsmall, hlarge⟩ := h2 k
  refine ⟨n, hkn, hmers, ?_⟩
  intro p hp hp2
  by_cases hpk : p ≤ k
  · exact hsmall p hp hp2 hpk
  · by_cases hpn : p ≤ n
    · exact h_gt_k k n p hkn hp (by omega) (hlarge p hp hp2 (by omega) hpn)
    · rw [h_gt_n k n p hkn hp (by omega)]
      omega

end OMA.R_Erdos396_erdos_396_R24_H2_R1
