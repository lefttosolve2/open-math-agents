import Mathlib

/-!
# A uniform upper bound for the multipartition function
Source: https://mathoverflow.net/questions/199090
The asker wants an estimate for the multipartition function `p_k(n)` (the number of `k`-tuples of
partitions of sizes `a_1, ..., a_k` with `a_1 + ... + a_k = n`) that is uniform in both `k` and `n`,
or at least partial results (upper or lower bounds).
Claim: for all `k, n`, `p_k(n) <= exp (pi * sqrt (2 * k * n / 3))`.
This is the uniform version of the classical Hardy-Ramanujan-Erdos exponential bound for `k = 1`,
valid for every `k` and `n` simultaneously.
-/

namespace OMA.S_mo_199090

/-- The multipartition function: number of `k`-tuples of partitions with total size `n`. -/
noncomputable def multipartition (k n : ℕ) : ℕ :=
  Nat.card {f : Fin k → Σ a : ℕ, Nat.Partition a // ∑ i, (f i).1 = n}

theorem main : ∀ k n : ℕ,
    (multipartition k n : ℝ) ≤ Real.exp (Real.pi * Real.sqrt (2 * k * n / 3)) := by
  sorry

end OMA.S_mo_199090
