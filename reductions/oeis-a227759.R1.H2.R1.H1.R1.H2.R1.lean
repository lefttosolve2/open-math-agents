import OMAReductions.R_oeis_a227759_R1_H2_R1_H1_R1
import Mathlib

/-!
# Step `oeis-a227759…H2.R1.H1.R1.H2.R1`: split odd composites into prime powers and the rest

`H2` of that reduction: for every `n > 0` that is **odd and composite**, the sequence value is nonzero:

    ∀ n, 0 < n → Odd n → ¬ n.Prime → f n ≠ 0

An odd composite `n` is either a **prime power** `p^k` with `k ≥ 2`, or has at least two distinct prime factors —
a standard and genuinely meaningful dichotomy for arithmetic functions, since the two classes are handled by
completely different means:

* `H1` — `IsPrimePow n`: all the primality of `n` sits in a single prime, so the value of `f` is determined by a
  one-prime computation;
* `H2` — `¬ IsPrimePow n`: `n` has at least two distinct prime divisors, which is the case where multiplicativity
  and coprimality of the factorisation can be used.

Both classes contain odd composites (`9 = 3²` and `15 = 3·5`) and they exhaust the odd composites, so the split
loses nothing. `main` supplies the case by `by_cases` on `IsPrimePow n`.
-/

-- Reduction oeis-a227759.R1.H2.R1.H1.R1.H2.R1 of step oeis-a227759.R1.H2.R1.H1.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a227759_R1_H2_R1_H1_R1_H2_R1

open OMA.S_oeis_a227759

/-- The prime-power case. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → Odd n → ¬ n.Prime → IsPrimePow n → f n ≠ 0

/-- The case with at least two distinct prime factors. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → Odd n → ¬ n.Prime → ¬ IsPrimePow n → f n ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a227759_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n hn hodd hcomp
  by_cases hpp : IsPrimePow n
  · exact h1 n hn hodd hcomp hpp
  · exact h2 n hn hodd hcomp hpp

end OMA.R_oeis_a227759_R1_H2_R1_H1_R1_H2_R1
