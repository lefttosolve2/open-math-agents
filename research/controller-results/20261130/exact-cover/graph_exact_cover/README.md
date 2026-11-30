# Exact finite color-cover certificate

For the twelve-vertex graph `F` defined in [certificate.json](certificate.json), the independent color-cover number is **tau(F,4) = 9**.

The earlier w02 [COLOR_COVER.md](https://github.com/tharunekam/open-math-agents/blob/719c3fae0a23c0bd40618690a619f258349210d5/research/math-fleet/workers/w02/runs/20261130T035641Z/remaining_core/next_step/COLOR_COVER.md) already asserted this value using an exhaustive minimum-cover search. This package independently certifies that value with a compact lower-bound argument and a fresh check of the existing upper witness. It closes the previous independent audit's gap between an established upper bound of nine and the exact answer; it makes no novelty claim.

## Mathematical content

A family covers if, for every proper four-coloring and every selected apex color, one independent member displays each of the other three colors. The complete definition, graph, and proof are in [EXACT_COVER_PROOF.md](EXACT_COVER_PROOF.md).

The lower certificate consists of nine explicit proper-coloring/apex requirements. Their eligible maximal-independent-set families are six singletons and three pairs, all disjoint. Every independent set extends to a maximal one while preserving its displayed colors, so one independent set can satisfy at most one selected requirement. Every cover therefore needs at least nine members.

The upper certificate is an explicit family of nine independent sets. The checker verifies its cover condition against **all 30,096 labeled proper four-colorings** and all four apex choices, for **120,384 requirements**. This verification does not depend on choosing representatives under color symmetry.

## Reproduction

Run with Python 3 from this directory:

```sh
python3 verify_exact_cover.py
```

The checker uses only the standard library. It reconstructs the graph from its five-cycle construction, checks the complete set list against all 4,096 vertex subsets, checks the nine disjoint lower requirements, and exhaustively verifies the upper family. It writes [verification_result.json](verification_result.json); the elapsed time may vary between runs.

The saved successful run found 155 independent subsets, eighteen maximal independent sets, no proper three-coloring, and exactly 30,096 labeled proper four-colorings. The independent structural lower-bound review in the sibling `graph_exact_cover_review` directory proves completeness of the eighteen maximal sets by eleven original-vertex patterns and the five cases containing vertex 10. Its checker reaches the same lower bound without enumerating all vertex subsets or all colorings.

## Files

| File | Role |
|---|---|
| [EXACT_COVER_PROOF.md](EXACT_COVER_PROOF.md) | Complete ordinary proof, all nine lower rows, eighteen-set classification, and source attribution |
| [certificate.json](certificate.json) | Frozen exact graph, lower requirements, upper witness, and provenance |
| [verify_exact_cover.py](verify_exact_cover.py) | Self-contained exact finite checker |
| [verification_result.json](verification_result.json) | Saved successful exhaustive check |
| [manifest.json](manifest.json) | Claim, verification scope, source pins, and exact evidence hashes |
| [requirement_structure.json](requirement_structure.json) | Discovery output; not needed for certificate verification |

The frozen certificate SHA-256 is `cd4f9e5e5f295cdccdde2f669a35883be44a2984f7d7c06c5ba7df5697a5cc90`.

This is an ordinary mathematical and computational certificate. It does not claim Lean/kernel acceptance, catalog acceptance, or resolution of a larger conjecture. No external minimum-order statement such as `h_3(5) = 22` is assumed. The work uses only this example from `tharunekam/open-math-agents` and does not change any worker lease, catalog target, or source in the separate Lean-helper bundle.
