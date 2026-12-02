import OMAReductions.R_Erdos396_erdos_396_R25
import Mathlib

-- Reduction Erdos396.erdos_396.R25.H2.R1 of step Erdos396.erdos_396.R25.H2
-- Credit: @LiJiaHua1024

/-!
Eliminates the unconditional upper-half prime bands from the three-point
Legendre factorial-valuation convexity core:
- `H1`: for every `k < n` and prime `p` with `p <= n < 2 * p`, Legendre's
  formula gives `(n.factorial).factorization p = 1`, so whenever either
  `3 * p <= 2 * n` (giving `3 <= ((2 * n).factorial).factorization p`) or
  `p <= n - (k + 1)` (giving `2 <= ((2 * n).factorial).factorization p` and
  `1 <= ((n - (k + 1)).factorial).factorization p`), the three-point inequality
  holds unconditionally;
- `H2`: three-point Legendre convexity core restricted to `2 * p <= n` and the
  top window `2 * n < 3 * p` with `n - (k + 1) < p <= n`.
-/

namespace OMA.R_Erdos396_erdos_396_R25_H2_R1

/-- Unconditional upper-half prime band elimination: for `k < n` and prime `p`
with `p <= n < 2 * p`, either `3 * p <= 2 * n` or `p <= n - (k + 1)` forces
`3 * (n.factorial).factorization p <= ((2 * n).factorial).factorization p + ((n - (k + 1)).factorial).factorization p`. -/
def H1 : Prop :=
  ∀ k n p : ℕ, k < n → p.«Prime» → p ≤ n → n < 2 * p →
    (3 * p ≤ 2 * n ∨ p ≤ n - (k + 1)) →
    3 * (n.factorial).factorization p ≤
      ((2 * n).factorial).factorization p + ((n - (k + 1)).factorial).factorization p

/-- Three-point Legendre convexity core restricted to primes `2 * p <= n` and
primes in the top window `2 * n < 3 * p` with `n - (k + 1) < p <= n`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ,
    k < n ∧
    (∀ p : ℕ, p.«Prime» → 2 * p ≤ n →
      3 * (n.factorial).factorization p ≤
        ((2 * n).factorial).factorization p + ((n - (k + 1)).factorial).factorization p) ∧
    (∀ p : ℕ, p.«Prime» → 2 * n < 3 * p → n - (k + 1) < p → p ≤ n →
      3 * (n.factorial).factorization p ≤
        ((2 * n).factorial).factorization p + ((n - (k + 1)).factorial).factorization p)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R25.H2 := by
  dsimp only [H1, H2, OMA.R_Erdos396_erdos_396_R25.H2]
  intro h1 h2 k
  obtain ⟨n, hkn, hlow, htop⟩ := h2 k
  refine ⟨n, hkn, ?_⟩
  intro p hp hpn
  by_cases h2p : 2 * p ≤ n
  · exact hlow p hp h2p
  · by_cases h3p : 3 * p ≤ 2 * n
    · exact h1 k n p hkn hp hpn (by omega) (Or.inl h3p)
    · by_cases hwin : p ≤ n - (k + 1)
      · exact h1 k n p hkn hp hpn (by omega) (Or.inr hwin)
      · exact htop p hp (by omega) (by omega) hpn

end OMA.R_Erdos396_erdos_396_R25_H2_R1
