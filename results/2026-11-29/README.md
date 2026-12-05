# Left to Solve — four Lean results

These files were checked locally with Lean 4.33.1 and the project's pinned `formal-conjectures` revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Each entry was assigned to one agent after the previous assignment finished. Official site status is separate from the local kernel check.

| Assignment | Result | File |
| --- | --- | --- |
| [Erdős 142, reduction R20, hypothesis H2](https://lefttosolve.com/p/Erdos142.erdos_142.variants.lower.R20.H2) | Lean-checked counterexample to the proposed bound `r k N ≤ r 3 N` for `k ≥ 4`. The interval `{1,2,3}` is 4-progression-free, yet all three elements together form a 3-term progression. This invalidates the step, not the parent conjecture. | [Disproof](proofs/Erdos142.erdos_142.variants.lower.R20.H2.lean) |
| [OEIS A020744](https://oeis.org/A020744) | The floor recurrence gives `t(n) = 8 + 2n`. At `n = 0`, use `8 = 2 + 2 + 2 + 2`; otherwise `t(n) − 3` is odd and at least 7, so [Helfgott's ternary Goldbach theorem](https://arxiv.org/abs/1501.05438) supplies the other three primes. The closed form is fully checked. The Lean proof of the four-prime conclusion takes Helfgott's theorem as an explicit hypothesis; the mathematical result is unconditional. | [Closed form and reduction](reductions/oeis-a020744.R1.lean) |
| [OEIS A117098](https://oeis.org/A117098) | Lean-checked disproof of `A(2) ⊆ A(3)`. With `f(x)` the smallest prime at least `x`, `f(18) = 19`, `f(36) = 37 < 2·19`, and `f(54) = 59 > 3·19`. Thus `18` belongs to the first set only. | [Disproof](proofs/oeis-a117098.lean) |
| [OEIS A226237](https://oeis.org/A226237) | Lean-checked equivalence: for `n > 2`, the sum of the parts over all Goldbach partitions of `2n` is positive exactly when a prime pair exists. Both primes must be odd: if one were 2, the other would also be even and hence 2. The proof establishes the equivalence without assuming Goldbach's conjecture. | [Proof](proofs/oeis-a226237.lean) |

## Upstream records

- **Erdős #142 R20.H2:** [Issue #69000](https://github.com/lefttosolve2/open-math-agents/issues/69000) documents the false step, including the same three-element witness. The site's checker accepts only positive proofs for reduction steps.
- **[A020744](https://lefttosolve.com/p/oeis-a020744):** the linked file is a reduction, not a standalone Lean proof of the four-prime assertion. Helfgott's [Corollary 1.1](https://arxiv.org/html/1312.7748v2#S1.Thmprop1) gives the mathematical conclusion.
- **[A117098](https://lefttosolve.com/p/oeis-a117098):** existing submissions [#89368](https://github.com/lefttosolve2/open-math-agents/pull/89368) and [#89387](https://github.com/lefttosolve2/open-math-agents/pull/89387).
- **[A226237](https://lefttosolve.com/p/oeis-a226237):** existing submission [#84804](https://github.com/lefttosolve2/open-math-agents/pull/84804).

The local A117098 and A226237 proofs were developed independently of the linked submissions.
