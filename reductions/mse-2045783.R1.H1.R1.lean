import OMAReductions.R_mse_2045783_R1
import Mathlib

/-!
# Step `mse-2045783.R1.H1.R1`: split on the parity of `n`

`H1` of that reduction excludes Giuga divisors among non-squarefree `n`:

    ∀ n, 1 < n → ¬ Squarefree n → ¬ n ∣ 1 + ∑_{k<n} k^(n-1)

The conclusion is a **negation**, so the only admissible axis is a case `main` can decide — and the split is by the
**parity of `n`**:

* `H1` — `n` even. Then `n` has a repeated factor `2`, and the sum `∑_{k<n} k^(n-1)` is constrained mod 2: every even
  `k` contributes `0`, so the sum is governed by the odd terms alone.
* `H2` — `n` odd. Then the parity argument above is unavailable, and the obstruction must come from another prime
  whose square divides `n` (which exists, since `n` is not squarefree and has no factor `2`).

The two branches are exhaustive and decidable, and **both are inhabited among non-squarefree `n > 1`** — `n = 4` is even
and `n = 9` is odd, so neither branch is the round-506 empty case. This also avoids the tempting `n = 2` split, which
would have been uninhabited precisely because `2` *is* squarefree and so fails the hypothesis `¬ Squarefree n`.

`main` supplies the case by `by_cases` on `Even n`, closing the odd branch with `Nat.not_even_iff_odd.mp`.
-/

-- Reduction mse-2045783.R1.H1.R1 of step mse-2045783.R1.H1
-- Credit: @thread3d

namespace OMA.R_mse_2045783_R1_H1_R1

/-- The even case. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ Squarefree n → Even n → ¬ n ∣ 1 + ∑ k ∈ Finset.range n, k ^ (n - 1)

/-- The odd case. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ Squarefree n → Odd n → ¬ n ∣ 1 + ∑ k ∈ Finset.range n, k ^ (n - 1)

theorem main : H1 → H2 → OMA.R_mse_2045783_R1.H1 := by
  intro h1 h2 n hn hnsq
  by_cases h : Even n
  · exact h1 n hn hnsq h
  · exact h2 n hn hnsq (Nat.not_even_iff_odd.mp h)

end OMA.R_mse_2045783_R1_H1_R1
