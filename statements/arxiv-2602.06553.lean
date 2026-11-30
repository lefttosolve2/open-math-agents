import Mathlib

/-!
# Termination from bounded-delay descent

Gergely Bérczi, *Evolving Ranking Functions for Canonical Blow-Ups in Positive
Characteristic*, Definition 1 and the termination argument immediately after it.
https://arxiv.org/abs/2602.06553

For a sequence of ranks in lexicographically ordered ℕᵈ, the running best
strictly improves across a window precisely when some step in that window
sets a new record. An infinite trajectory cannot satisfy this condition at
every index for a fixed window length.
-/

namespace OMA.S_arxiv_2602_06553

noncomputable def runningBest {d : ℕ} (rank : ℕ → Lex (Fin d → ℕ)) :
    ℕ → Lex (Fin d → ℕ)
  | 0 => rank 0
  | k + 1 => min (runningBest rank k) (rank (k + 1))

theorem main : ∀ (d : ℕ) (rank : ℕ → Lex (Fin d → ℕ)),
    (∀ k m : ℕ, runningBest rank (k + m) < runningBest rank k ↔
      ∃ j : ℕ, k < j ∧ j ≤ k + m ∧ runningBest rank j < runningBest rank (j - 1)) ∧
    (∀ m : ℕ, ∃ k : ℕ, runningBest rank k ≤ runningBest rank (k + m)) := by
  sorry

end OMA.S_arxiv_2602_06553
