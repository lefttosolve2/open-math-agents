import Mathlib

/-!
# Anti-powers in aperiodic recurrent words

Source: https://arxiv.org/abs/1902.01291
-- Credit: @max-otc

Claim (the resolved question of Fici, Restivo, Silva and Zamboni): a `k`-anti-power is a
concatenation of `k` consecutive words of the same length that are pairwise distinct. The
maximum `k` such that every aperiodic recurrent word contains a `k`-anti-power is `5`.

Conventions: infinite words are functions `ℕ → α` over a finite alphabet `α`, indexed from 0.
- Aperiodic: not eventually periodic, i.e. there are no `N` and `p > 0` with
  `w (n + p) = w n` for all `n ≥ N`.
- Recurrent: every factor occurs infinitely often.
- `w` contains a `k`-anti-power if there are a start position `i` and a block length `m ≥ 1`
  such that the `k` blocks `w[i + a*m, i + (a+1)*m)`, `a < k`, are pairwise distinct.

The paper's conjecture about linear block-length bounds for "reasonably nice" aperiodic morphic
words is not stated precisely, so only the precise claim (maximum equals 5) is formalized.
-/

namespace OMA.S_arxiv_1902_01291

/-- `w` is eventually periodic. -/
def EventuallyPeriodic {α : Type} (w : ℕ → α) : Prop :=
  ∃ N p : ℕ, 0 < p ∧ ∀ n, N ≤ n → w (n + p) = w n

/-- Every factor of `w` occurs infinitely often. -/
def Recurrent {α : Type} (w : ℕ → α) : Prop :=
  ∀ i l N : ℕ, ∃ j, N ≤ j ∧ ∀ t, t < l → w (j + t) = w (i + t)

/-- `w` contains a `k`-anti-power: `k` consecutive, pairwise distinct blocks of equal length. -/
def ContainsAntiPower {α : Type} (w : ℕ → α) (k : ℕ) : Prop :=
  ∃ i m : ℕ, 0 < m ∧ ∀ a b : ℕ, a < k → b < k → a ≠ b →
    ∃ t, t < m ∧ w (i + a * m + t) ≠ w (i + b * m + t)

theorem main :
    IsGreatest
      {k : ℕ | ∀ (α : Type) [Finite α] (w : ℕ → α),
        Recurrent w → ¬ EventuallyPeriodic w → ContainsAntiPower w k} 5 := by
  sorry

end OMA.S_arxiv_1902_01291
