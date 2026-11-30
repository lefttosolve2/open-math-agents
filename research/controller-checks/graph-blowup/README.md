# Independent graph helper checks

This isolated branch develops complementary color-cover lemmas for
`tharunekam/open-math-agents`. It changes no worker branch, worker or target
lease, catalog proof, official checker, dependency pin, or runtime trust setting.

## Exact mathematical contribution

For a graph `G`, an independent indexed family `I : J → Set V` covers if
for every proper `k`-coloring and every proposed apex color `a`, some `I j`
contains a vertex of every color other than `a`.

The first four new declarations transport these families through an independent
blowup `G.comap f`. Preimages lift covers along a surjection; images project
covers without requiring surjectivity. The resulting equivalence preserves
the index type and, in its `Fin r` specialization, every feasible clone count.
No finiteness, positive-palette, triangle-free, or chromatic-number assumptions
are added. The original checked color-cover source is preserved verbatim as
a byte prefix; its immutable identity is recorded in `manifest.json`.

Four further declarations prove the analogous invariance for adjoining any
type of isolated vertices, using the chosen apex color on all isolates in
the reverse direction.

`Guard.lean` independently writes all eight full types. Each named guard is
proved by the root-qualified source declaration. The driver appends an axiom
query for each source theorem and each guard. It accepts only actual Lean
exit zero with all sixteen expected reports and only `propext`,
`Classical.choice`, and `Quot.sound` in their transitive axiom sets.

## Verification boundary

At initial publication the new source is an uncompiled candidate with two
independent mathematical/static reviews. The workflow must produce actual
compiler evidence before any new kernel-check claim. The source and guard
are bound to Git blobs and SHA-256 digests in the manifest. The workflow
records the event commit, assembled source, exact compiler version and
dependency revisions, command, output, exit code, and axiom sets.

The workflow uses the existing `math-fleet-verify` concurrency group without
cancelling in-progress checks, a read-only token, pinned Actions, pinned Lean
4.33.1 and Mathlib, and a restore-only dependency cache. It does not write to
the repository or submit a catalog result. Its verdict is explicitly a
generic helper verdict, never official catalog acceptance or closure of
Erdős 1013.

## Related ordinary results

The accompanying mathematical audit proves isolated-vertex invariance and
shows that a minimum-cost triangle-free base of chromatic number at least
two has neither isolated vertices nor distinct false twins. An exact finite
counterexample explains why strict neighborhood containment or a retraction
cannot replace the adjacency equivalence used here.

The separate cyclotomic audit establishes a negative degree-seven coefficient
of the full mean's logarithmic derivative. It excludes that stronger
positivity mechanism and does not refute the original nonnegativity claim.
The Möller source note resolves a citation gap by distinguishing its signed
mean formula from its conjectured bound. These ordinary results are preserved
under `research/controller-results/20261130/`.

Completed hosted evidence and subsequent mathematical work will be recorded
as separate immutable checkpoints. No outstanding parent conjecture is
marked solved by this branch.
