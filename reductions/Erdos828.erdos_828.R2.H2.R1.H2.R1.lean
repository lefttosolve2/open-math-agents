import OMAReductions.R_Erdos828_erdos_828_R2_H2_R1
import Mathlib

/-!
# Step `Erdos828…R2.H2.R1.H2.R1`: split off `k = 1`

`H2` of that reduction: for every **odd** `k` and every bound `N` there is `n ≥ N`, `n ≥ k`, `n` odd, with
`n.totient ∣ (n - k)`.

The split is by `k = 1` versus `k ≠ 1`, and both branches are inhabited (both `1` and `3` are odd), so the
dichotomy respects the round-506 requirement that neither branch be empty:

* `H1` — `k = 1`: the condition becomes `n.totient ∣ (n - 1)`. Here `n - 1` is divisible by every prime factor
  of `n` but by no prime dividing `n` to the first power in `n` itself, so the divisibility is a *very* strong
  constraint on `n`'s factorisation: `n` must be squarefree-compatible with `n - 1` in a rigid way. This is a
  genuinely special case, and `k = 1` is the only value for which the subtracted quantity is `n - 1`.
* `H2` — `k ≠ 1` (and odd, so `k ≥ 3`): `n - k` is a different offset, and no `n - 1` rigidity applies.

Isolating `k = 1` states the open content over `k ≥ 3` only, which is the form a construction would target.
`main` supplies the case by `by_cases`.
-/

-- Reduction Erdos828.erdos_828.R2.H2.R1.H2.R1 of step Erdos828.erdos_828.R2.H2.R1.H2
-- Credit: @thread3d

namespace OMA.R_Erdos828_erdos_828_R2_H2_R1_H2_R1

/-- The boundary case `k = 1`. -/
def H1 : Prop :=
  ∀ k : ℕ, Odd k → k = 1 → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ k ≤ n ∧ Odd n ∧ n.totient ∣ (n - k)

/-- The case `k ≥ 3` (odd). -/
def H2 : Prop :=
  ∀ k : ℕ, Odd k → k ≠ 1 → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ k ≤ n ∧ Odd n ∧ n.totient ∣ (n - k)

theorem main : H1 → H2 → OMA.R_Erdos828_erdos_828_R2_H2_R1.H2 := by
  intro h1 h2 k hk N
  by_cases h1k : k = 1
  · exact h1 k hk h1k N
  · exact h2 k hk h1k N

end OMA.R_Erdos828_erdos_828_R2_H2_R1_H2_R1
