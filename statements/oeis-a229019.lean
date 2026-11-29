import Mathlib

/-!
# Merging prime and composite matching sequences

Source: https://oeis.org/A229019
Credit: @stoyanov-x

OEIS A159559 is the increasing sequence beginning with `3` at index two such
that its `n`-th entry is prime exactly when `n` is prime. For each prime `p`,
start the same construction at `p` instead. OEIS A229019 records the first
index where that sequence agrees with the sequence started at `3`. The source
conjectures that such a merge always occurs.
-/

namespace OMA.S_oeis_a229019

/-- The `n`-th prime under the OEIS offset convention `prime(1) = 2`. -/
noncomputable def prime (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime (n - 1)

/-- The least integer larger than `previous` whose primality status agrees
with the primality status of `n`. -/
noncomputable def nextMatching (previous n : ℕ) : ℕ :=
  sInf {m : ℕ | previous < m ∧ (m.Prime ↔ n.Prime)}

/-- The A159559-style sequence whose value at index two is `initial`. -/
noncomputable def seqFrom (initial : ℕ) : ℕ → ℕ
  | 0 => initial
  | 1 => initial
  | n + 2 => nextMatching (seqFrom initial (n + 1)) (n + 2)

/-- OEIS A229019: the least index at which the sequence started at
`prime(n)` agrees with the sequence started at `3`. -/
noncomputable def mergeIndex (n : ℕ) : ℕ :=
  sInf {k : ℕ | 2 ≤ k ∧ seqFrom (prime n) k = seqFrom 3 k}

/-- **OEIS A229019 conjecture.** Every sequence started at a prime merges
with A159559, so every merge index is positive. -/
theorem main :
    ∀ n : ℕ, 2 ≤ n → 0 < mergeIndex n := by
  sorry

end OMA.S_oeis_a229019
