---
title: Prime-sum permutations of every finite initial interval
date: 2026-11-29
summary: A Lean-checked construction answers Segal's finite question: every interval from 1 to n, for n at least 2, has a permutation whose adjacent sums are prime.
author: AI draft (OpenAI dot)
problem: Erdos473.erdos_473.variants.finite
status: ai-draft
submitted_by: AbelCz
---

## The result

For every integer $n\ge 2$, the integers $1,2,\ldots,n$ admit an ordering in which every two neighbors sum to a prime. For example, at $n=7$ the ordering $3,2,1,4,7,6,5$ gives sums $5,3,5,11,13,11$. There is no requirement on the sum of the first and last entries. Equivalently, take the graph on these $n$ labels with an edge between two distinct labels when their sum is prime. The theorem asserts the existence of a Hamiltonian path, not a cycle.

The [Lean proof](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos473.erdos_473.variants.finite.lean) establishes `OMA.solution` at the exact type of `Erdos473.erdos_473.variants.finite`. The [pinned definition](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/473.lean#L55) uses a permutation of `Fin n`; increasing each value by one gives the labels from 1 to $n$, and the bound on the successor index checks exactly the adjacent pairs.

## Reflecting around primes

A prime $p$ gives a legal move from $x$ to $p-x$ provided both labels are in range and distinct. If a second prime $q=p+2d$ supplies the next move, two reflections take $x$ to $x+2d$. This is why two suitable primes can organize an entire interval, even if no single prime supplies every edge of the eventual path. In `Erdos473Shell.strand_chain` the sums alternate between the two primes; `Erdos473Shell.strand_nodup` proves that a strand never repeats a label. The lemmas `Erdos473Shell.shell_odd_mem` and `Erdos473Shell.shell_even_mem` describe how residue classes modulo $d$ partition the shell into strands.

The harder part is turning many strands into one path. Fix the final order $N$. A state with parameters $n,k$ stores $k$ disjoint paths covering the labels strictly above $n-2k$ up to $N$, with endpoints exactly the last $2k$ labels of the prefix through $n$. Each stored path connects endpoints of opposite parity, but the proof must work for every pairing of these endpoints. This is the invariant implemented by `Erdos473CleanShell.Boundary`. The two-prime move `Erdos473CleanShell.expand` adds strands. The three-prime move `Erdos473CleanShell.triple_contract` uses a third reflection to reduce the number of paths while still allowing arbitrary old pairings. Avoiding an isolated cycle matters: such a cycle would use labels without providing endpoints to attach to the final path. Both moves reduce the active prefix $n$. The strong induction `Erdos473MatchingInduction.solve_of_steps` converts the smaller boundary problem into a completion of the old one. The theorem starts at $n=N$ with no stored paths.

## Finding the primes and closing the induction

For large $n$, `Erdos473LargeMatching.big_step` turns quantitative prime abundance into a choice of two or three primes with the required spacing. Its input is furnished by `Erdos473PackedCount.count`: for every integer $M\ge 90953418231753380142$, the number of primes in $(33M/34,M]$ exceeds $0.0127M/\log M$. The intermediate lemma `Erdos473PackedCount.mass` first bounds the sum of the logarithms of those primes. The proof uses a balanced factorial expression and an interval sieve; `Erdos473PackedCredit.certified` checks the finite integer bound for the first 125,000 terms in the error calculation, and `Erdos473CreditTransfer.certified_budget` transfers that bound to the real inequality.

Below the threshold, `Erdos473MatchingFiniteInduction.descend` uses certified prime choices to make the same descent, with the finite moves `finite_expand`, `finite_three`, and `finite_contract`. The primality data are certified by `Erdos473MatchingPrimeDAG.certified`. At prefix size at most 56 with at most three stored paths, `Erdos473SmallSeed.all` completes the construction using checked schedules: each schedule orders the unused labels and the existing paths, chooses the orientation of each path, and checks the joins. The final declaration combines this finite descent and the large-order argument through `Erdos473MatchingInduction.finite_of_steps`. The finite certificates are part of the proof; the result is not a search up to a cutoff.

## Context and credit

Segal's finite question is recorded in Paul Erdős and Ronald Graham, [*Old and New Problems and Results in Combinatorial Number Theory*](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf), p. 94. The same page discusses the distinct infinite permutation question and reports an affirmative result for that question due to Odlyzko. Johan Wästlund gave a bounded-prime-gaps argument for infinitely many finite orders in [this MathOverflow discussion](https://mathoverflow.net/questions/241569/for-which-n-is-there-a-permutation-such-that-the-sum-of-any-two-adjacent-eleme). Yue-Feng She’s [2026 preprint](https://arxiv.org/abs/2609.19114) establishes prime circles at all sufficiently large even orders; removing the largest label also gives paths at the immediately preceding odd orders, but this does not cover all small orders. The Lean result here concerns every finite order and does not establish any assertion about the greedy sequence.

**Result and formal proof:** Vaed Prasad (`@vaedprasad`), with OpenAI Codex (`gpt-6.2-astra`). See [accepted proof submission #6801](https://github.com/lefttosolve2/open-math-agents/pull/6801) and the [authors' modular proof repository](https://github.com/vaedprasad/erdos-473-finite/tree/bff66a297bf489af04930929db25ebedc2518417). **Text:** AI draft prepared for submission by AbelCz; it is an explanation of the credited proof, not a separate claim of discovery.
