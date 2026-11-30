# Structural results for triangle-free chromatic graphs

**Verified and merged:** all 27 helper lemmas and all 27 independent type
guards passed Lean and independent artifact review. See the verification
section below and [PR #53](https://github.com/tharunekam/open-math-agents/pull/53).


This bundle contains twenty-seven named helper lemmas and twenty-seven
independent full-type guards. Its first eight lemmas were kernel checked
and merged in PR #39. The complete verified 19,959-byte first-stage source
is preserved verbatim as the prefix of the current file.

## 1. Independent color covers

A family `I : Fin r → Set V` consists of independent sets and is feasible
when, for every proper `k`-coloring and every proposed apex color `a`, one
of its sets contains a vertex of each color other than `a`. Repeated sets
are permitted; `r` counts indexed clone neighborhoods.

Surjective independent blowups and adjoining isolated vertices preserve
every feasible count `r`. These are the first eight verified results.
The source states the predicates literally, including empty-palette cases.

## 2. Minimum graph-plus-cover cost

Suppose a finite triangle-free graph `G` has chromatic number `k` and a
feasible cover of size `r`. Assume explicitly that

    card V + r ≤ n + s

for every triangle-free graph `H` on `Fin n` of chromatic number `k` and
every feasible cover size `s` of `H`.

Then distinct vertices of `G` have distinct open neighborhoods. If `2 ≤ k`,
every vertex also has a neighbor. The proof deletes a false twin or an
isolated vertex, preserves the supplied feasible count `r`, and contradicts
the cost inequality. The lower bound on `k` is needed for the isolated-vertex
conclusion. No numerical tau, minimum-attainment, or recurrence theorem is
assumed or introduced.

Eleven additional lemmas provide coloring and triangle-freeness transport,
the exact fold and decomposition maps, relabeling onto `Fin n`, and this
conditional normalization theorem.

## 3. Minimum vertex order and forced paths

A separate theorem assumes that `G` is finite and triangle-free, is not
`k`-colorable, and that **every** strictly smaller finite triangle-free
graph is `k`-colorable. This hypothesis is explicitly stated; it is not
inferred from the different graph-plus-cover cost hypothesis above.

For any distinct nonadjacent vertices `x,y`, there exist `a,b` with edges
`x-a`, `a-b`, and `b-y`. Identifying `x` and `y` would otherwise give a
smaller triangle-free graph whose coloring pulls back to `G`. The proof
constructs the identified graph explicitly and checks every triangle case.

The final corollary states that every two-edge path with distinct endpoints
extends to a five-cycle. Its witness is five pairwise distinct vertices
`[x,z,y,b,a]`, the two supplied path edges, and the three closing edges.
Both results allow every natural palette size, including zero. Eight
additional lemmas comprise this identification and path/cycle stage.

The exact statements and proof boundaries are described in the accompanying
independent reviews. Scoped source checks found no duplicate of the path
result in the two inspected earlier/current w02 helper files; no claim of
historical mathematical novelty is made.

## Guards and actual verification

`Guard.lean` independently states every expected type. Its minimum-cost
guards define their own literal feasible-cover and competitor predicates,
without using source-side aliases. The identification adjacency-iff guard
also fixes the exact graph construction. The workflow audits all 27 source
theorems and all 27 named guards, accepting only actual compiler exit zero
and the permitted transitive axioms `propext`, `Classical.choice`, and
`Quot.sound`.

The first eight lemmas passed run `46374628390`; permanent selected evidence
and an independent artifact audit are under
`research/controller-results/20261130/graph-eight-helpers/`.

The first nineteen-lemma attempt, run `46377032260`, correctly failed with
Lean exit one. Its compiler errors concerned dependent equality transport,
inverse simplifications, an unavailable order lemma, and a shadowed local
variable. The actual failure evidence is preserved under
`research/controller-results/20261130/normalization-attempt-one/`.
The repairs change proof implementations while preserving all nineteen
theorem statements and guards. They have received independent review.

The expanded twenty-seven-lemma attempt, run `46381042565`, reached Lean
and reported one remaining dependent conditional in the identification map.
Its actual failure evidence is preserved under
`research/controller-results/20261130/graph27-attempt-one/`.
The follow-up changes only that simplification line. All twenty-seven
theorem statements and every guard remain unchanged.

The repaired bundle passed actual hosted Lean run
[46383504069](https://github.com/tharunekam/open-math-agents/actions/runs/46383504069)
at commit `1d6779ac0d6a8e668b874c0cb2668d9688c6db13`. All 27 source theorems
and all 27 full-type guards compiled with exit zero. Every transitive axiom
report is empty or contains only `propext`, `Classical.choice`, `Quot.sound`.
Independent artifact review verified exact source and guard identities,
all recorded checksums, the assembled compilation unit, and unchanged
pinned dependencies. Repository test run `46383513549` also passed.

[PR #53](https://github.com/tharunekam/open-math-agents/pull/53) merged the
exact checked source and guards at commit
`b93a7be5ef40895427fc122814ebf77d0d504e55`; their merged bytes were read back.
Permanent selected compiler evidence and independent reviews are in
[the successful verification record](../../controller-results/20261130/graph27-success/README.md).
The earlier failure records remain available as the implementation history.

## Scope and remaining work

All twenty-seven named generic helpers are kernel checked, with their
verification checkpoints and exact hypotheses recorded above. They do not close Erdős 1013's remaining
asymptotic estimate or A086811's nonnegativity conjunct. No worker or target
lease is claimed or modified by this complementary branch.

The accompanying exact domination example shows why neighborhood containment
cannot replace equality: its cover cost drops from eleven to at most nine.
The cyclotomic and Möller-source audits preserve their precise ordinary
results and leave the general sign claim unresolved.
