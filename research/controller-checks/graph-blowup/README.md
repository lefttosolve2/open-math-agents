# Normalize minimum-cost independent color-cover bases

The first eight helper results were kernel checked and merged in PR #39,
at commit `119a95fc955090ef63d7ad26b9e9edebe9643fb0`. The next eleven
declarations compose those invariances into a conditional normalization
theorem for a minimizing finite graph/cover pair. The combined source
preserves all 19,959 bytes of the verified first-stage source as its prefix.

## Mathematical statement

An indexed family of independent sets `I : Fin r → Set V` is feasible for
`G` and palette size `k` when, for every proper `k`-coloring and every
proposed apex color `a`, one of the sets contains a vertex of every color
other than `a`. Repeated sets are permitted; `r` is the actual number of
indexed clone neighborhoods.

Suppose `G` is finite and triangle-free, has chromatic number exactly `k`,
and has a feasible cover of size `r`. Assume explicitly that

    card V + r ≤ n + s

for every triangle-free graph `H` on `Fin n` of chromatic number exactly
`k` and every feasible cover of `H` of size `s`.

The new theorem proves that if `2 ≤ k`, every vertex of `G` has a neighbor
and distinct vertices have distinct open neighborhoods. The separate
no-false-twins theorem needs no lower bound on `k`. The lower bound is
needed for the no-isolates conclusion: a single isolated vertex is a
minimum base at chromatic number one.

This statement assumes an explicit minimizing feasible pair. It introduces
no numerical minimum-cover definition and assumes no unproved attainment
or recurrence theorem. Both reductions preserve the supplied count `r`
while deleting one vertex, which directly contradicts the displayed bound.

## Proof organization

The nineteen named helpers comprise:

1. Eight previously verified cover-transport and equivalence results for
   surjective independent blowups and isolated-vertex extensions.
2. Four coloring and triangle-freeness equivalences for those constructions.
3. A precise false-twin folding map, cover transport through a graph
   isomorphism, and an isolated-vertex decomposition isomorphism.
4. A smaller-base contradiction, the two separate normalization results,
   and their conjunction.

`Guard.lean` independently states every expected type. For the final four
guards, `ExpectedFeasible` and `ExpectedMin` spell out the literal
mathematical predicates within the guard namespace; they do not use any
predicate or alias from the source. The source theorems appear only as
root-qualified proof terms.

## Verification checkpoints

The first eight helpers and eight full-type guards passed pinned Lean
4.33.1 compilation and every allowed-axiom check in run `46374628390`.
Independent artifact review verified the exact source/guard bytes,
assembled compilation unit, all report names, exit zero, and unchanged
before/after compiler and package identities. Permanent selected evidence
is under `research/controller-results/20261130/graph-eight-helpers/`.

At publication of this next candidate, the eleven added declarations have
independent mathematical and API reviews but still require their actual
hosted kernel check. The workflow audits all nineteen source declarations
and all nineteen independent guards together. Its only driver change is
raising the bounded declaration-pair count from twelve to thirty-two to
fit this nineteen-pair bundle. Source-size bounds, forbidden constructs,
exact-hash binding, axiom allowlist, compiler/dependency pins, timeout,
read-only permissions, restore-only cache, and shared verification queue
are unchanged. Actual results are recorded as separate immutable evidence.

## Scope

These results justify removing isolated vertices and exact false twins
from finite minimum-cost base searches. The independently checked
counterexample under `research/controller-results/20261130/next_target_handoff/`
shows why strict neighborhood containment is insufficient: its cover
cost can fall from eleven to at most nine.

No worker or catalog target ownership is claimed. This work does not prove
the still-missing asymptotic estimate in Erdős 1013 or the nonnegativity
conjunct in A086811. The accompanying primary-source and exact-arithmetic
audits retain those unresolved boundaries explicitly.
