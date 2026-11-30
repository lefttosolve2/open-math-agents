# Continue from the checked finite minimum bridge

## Start from the actual checkpoint

There are 19 distinct kernel-checked helper theorems. The first 15 source/guard pairs have their full 30-report successful run [46362559988](https://github.com/tharunekam/open-math-agents/actions/runs/46362559988). The final 4 pairs passed [46364122039](https://github.com/tharunekam/open-math-agents/actions/runs/46364122039), with 8 actual reports. All 19 source and guard declarations compiled together in that last run. The earlier exact-minimum attempt 46363479329 remains rejected and must not be counted.

Use the source and guard identities in [EXACT_MINIMUM_VERIFICATION.json](EXACT_MINIMUM_VERIFICATION.json). The final source is ColorCoverExactMinimum.lean; the final guard is ExactMinimumGuards.lean with the canonical `_root_.InfSet.sInf` projection.

Acquire the w02 worker through the existing coordinator before writing. Preserve the owner-repository scope and exact expected-head transitions. Current ownership comes from CONTROL, not from a historical STATE entry.

## Immediate next theorem: full neighborhood cloning

Prove this statement with a fresh independent full guard:

```lean
theorem full_neighborhood_extension
    {V : Type u}
    (G : SimpleGraph V)
    {k : ℕ}
    (hk : 0 < k)
    (hchromatic : G.chromaticNumber = (k : ℕ∞)) :
    (MathFleetColorCover.extension G
      (fun v : V => G.neighborSet v)).chromaticNumber =
        (k : ℕ∞) + 1
```

This is the next proposed obligation, not an already compiled theorem. Triangle-freeness is unnecessary for the chromatic increase; it is needed separately to show the extension remains triangle-free.

Use `MathFleetColorCover.chromaticNumber_eq_succ_iff` after deriving the base's k-colorability from its exact chromatic number. It reduces the lower bound to the verified cover criterion.

For a proper k-coloring c and an apex color a, suppose no open neighborhood displays every other color. For each vertex, choose an absent color different from a. Recolor vertices currently colored a with their chosen absent colors, retaining all other colors. The original a-class is independent; an edge with exactly one recolored endpoint is valid because its new color was absent from that endpoint's neighborhood. The new proper k-coloring omits a, contradicting surjectivity of every optimal k-coloring.

The relevant pinned API is:

```lean
lemma SimpleGraph.chromaticNumber_eq_iff_forall_surjective
    (hG : G.Colorable n) :
    G.chromaticNumber = n ↔
      ∀ C : G.Coloring (Fin n), Function.Surjective C
```

It was read in Mathlib/Combinatorics/SimpleGraph/Coloring/Vertex.lean, Git blob `8116036b084a495c605567b6888bbf1adfc8bee1`, at pinned Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. Inspect exact binder context when implementing. The deprecated Coloring.lean module only reexports Vertex.

## Define the finite cover quantity with its palette explicit

For I : Fin m → Set V, define Covers G I k as the exact statement already characterized by `not_colorable_iff`:

```lean
∀ c : G.Coloring (Fin k), ∀ a : Fin k,
  ∃ j : Fin m, ∀ b : Fin k, b ≠ a →
    ∃ v : V, v ∈ I j ∧ c v = b
```

A valid independent cover also requires `∀ j, G.IsIndepSet (I j)`.

Define tau G k as the natural-number infimum of all m for which such a finite indexed independent cover exists. Keep k as a parameter even when prose abbreviates tau(F) for a graph known to have exact chromatic number k.

**Prove nonemptiness before using Nat.sInf_mem.** An empty natural-number infimum is zero, so omitting existence would create a false claim about the minimum.

For a finite triangle-free graph of exact positive chromatic number k, full neighborhood cloning supplies an independent cover indexed by V. The triangle-free hypothesis supplies independent neighborhoods. Reindex V onto Fin(card V) to prove existence and tau G k ≤ card V. Nat.sInf_mem then supplies an attained cover of size tau. Nat.sInf_le supplies the bound tau ≤ m for each explicit cover.

## Transport only the finite data needed

Two transports suffice initially.

1. An index equivalence J ≃ Fin m reindexes a neighborhood family and its cover/independence proofs.
2. A graph isomorphism e : F ≃g F' transports neighborhoods by I'(j) = {x | e.symm x ∈ I(j)}. Pull a coloring of F' back to F, apply the old cover, then map its witness forward.

Use overFin and overFinIso for finite original vertex types. A general isomorphism-invariance framework for tau is not required before the recurrence; transporting an actual family and applying its minimum bound is enough.

## Attain the base-cost minimum

For each k, define the set of costs n + tau F k for triangle-free F on Fin n with exact chromatic number k.

Prove this set nonempty before applying Nat.sInf_mem. For k at least 2, the existing accepted H1 proof uses the pinned `SimpleGraph.exists_cliqueNum_eq_two_chromaticNumber_eq` API to provide a finite graph witness. For k=1, the one-vertex edgeless graph is explicit. The cost set need not be finite: nonempty subsets of the natural numbers have least elements.

The generic literal-minimum expression is independently compared with the pinned catalog h3 definition. If adding a wrapper around the actual Erdos1013.h3 constant, use an unchanged verification route that supports that real import. Do not loosen the current Mathlib-only helper policy or call a different named definition an official catalog proof.

## Prove both inequalities for the recurrence

The target finite identity, for k at least 2, is:

h3(k+1) = 1 + min over finite triangle-free F with χ(F)=k of (card V(F) + tau(F,k)).

For the construction inequality, choose a cost-minimizing base and an attained independent cover. The checked color-cover characterization and triangle-free theorem give an extension of exact chromatic number k+1 and order n + tau +1. Reindex this explicit extension to Fin and insert it in the defining minimum.

For the reverse inequality, choose a minimum-order triangle-free graph H of exact chromatic number k+1 and a vertex a. The checked `base_chromaticNumber_eq_of_literal_minimum` with its shifted positive parameter gives exact base chromatic number k outside the closed neighborhood of a. The checked `decomposition_iso`, `not_colorable_at_iff`, and `card_decomposition` give an actual independent clone family indexed by neighbors of a, its cover condition, and the exact partition count.

Transport that family to Fin. It proves tau(base,k) ≤ degree(a); therefore 1 + minimum base cost ≤ card H. Combining the inequalities proves the recurrence. Equality tau(base,k) = degree(a) for every vertex in a minimum-order witness is then a consequence, not a prerequisite.

## Keep the endpoint and asymptotic boundaries

The recurrence with this exact-base family is asserted for k at least 2. At k=1, the minimum two-chromatic graph is K2; deleting a closed neighborhood leaves the empty graph, of chromatic number 0. An exactly one-chromatic base is nonempty, and a one-color cover needs one clone, so the corresponding base/clone/apex construction has at least 3 vertices. This explains the failed endpoint and the positive shifted index in the checked theorem.

Even the complete finite recurrence would not prove R2.H2. Full neighborhood cloning only gives tau(F,k) ≤ card V(F). The remaining all-index asymptotic requirement is a family of triangle-free k-chromatic bases, for every sufficiently large k, with both:

- card V(F_k) - h3(k) = o(h3(k));
- tau(F_k,k) = o(h3(k)).

The checked finite structure does not provide that family. Existing density results still permit exceptional indices and do not establish the uniform eventual assertion.

## Use the existing verification route

Keep `.github/workflows/math-fleet-w02-color-cover.yml` and its reviewed adapter unchanged. Publish immutable mathematical source and independently authored full guards first. Then publish a single request-only commit on the w02 branch naming exact source/guard commits, Git blobs, SHA256 values, and the new source/guard declarations.

The adapter requires actual compiler success and exact complete allowed-axiom reports. Reconstruct complete core evidence and compare it with the original manifest. Its displayed per-file evidence budget is 16 KiB: select the new pairs and preserve prior checked source/guard prefixes and their previous evidence, rather than miscounting repeated reports. Do not relax evidence acceptance or count a nonzero compiler exit as partial success.

Checkpoint useful proof work and concrete next actions before coordinator finish. The 10 existing hourly tasks are enabled; no duplicate timer is needed.
