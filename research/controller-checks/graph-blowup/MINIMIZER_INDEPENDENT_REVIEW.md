# Independent review: conditional minimum-cost base normalization

**Verdict: semantic and static API review passed. No source change proposed; author files were not edited. This review does not claim Lean elaboration or a kernel-verification result for the new declarations.**

| Reviewed file | Bytes | SHA256 |
|---|---:|---|
| `Extension.lean` | 10,047 | `5b5f742ac5ed329ff0b4a3411f1a03c1953b6ef26c89cb9a5e41039b9aee1e56` |
| `Guard.lean` | 2,518 | `2092207eb7a7131dbe129e80d19f89169f4349fcfd719d1dcee71113f38f6e62` |
| `declaration_manifest.json` | 689 | `14f35c959690815e93ca4f4b65f12fc720abb0051c3ccf3f1c8fc0f6862ee218` |

## Mathematical and API findings

1. **Smaller-base contradiction.** The graph is relabeled onto `Fin n` with `n = card V`. `overFinIso` is used in the correct direction. The triangle-free transfer uses the inverse copy; the chromatic equality uses the symmetric isomorphism equality followed by the supplied exact chromatic value. The covering-family equivalence transports forward. Applying the minimum hypothesis with the same clone count `r` gives `m + r ≤ n + r`; `Nat.le_of_add_le_add_right` and the strict cardinal inequality yield the contradiction.

2. **False twins.** The fold produces the exact equality `D.comap q = G` with a surjective `q`. Both triangle-freeness and covering feasibility therefore transfer in the direction used. The coloring equivalence is `G.Colorable n ↔ D.Colorable n`; its two implications correctly provide the opposite chromatic inequalities, and antisymmetry gives the required equality. No lower bound on the chromatic number is needed for this branch.

3. **Isolated vertices.** The decomposition is oriented from the isolated extension of the deleted graph to `G`. Its copy pulls triangle-freeness back, while the inverse coloring and covering equivalences pull the supplied properties back. In the chromatic argument, writing `k = l + 1` and using `2 ≤ k` gives `0 < l`. Consequently the positive-palette equivalence applies both at `l + 1` and at `l`, preserving colorability and the required noncolorability. The successor characterization and `Nat.cast_succ` then recover the exact chromatic value. The exceptional `k = 0` branch is explicitly contradictory. The actual one-color exception is excluded by the stated hypothesis.

4. **Final conjunction.** The combined theorem invokes the two correctly scoped conclusions. It concludes that every vertex has a neighbor and that distinct vertices have different open neighborhoods.

## Assumptions and guards

The cover is supplied at an actual finite count `r`. The minimum hypothesis explicitly compares the current cost with every graph on `Fin n`, every feasible competitor count `s`, triangle-freeness, and the same exact chromatic number. It does not assert existence of a minimizing pair, define an infimum, or assume an unproved attainment statement.

The guard-side `ExpectedFeasible` and `ExpectedMin` definitions are independent literal expansions of the intended mathematical predicates. They do not alias a source-side definition. Their binder orders, conjunctions, color/apex quantifiers, competitor range, and cost inequality match the four source types. The source declarations appear only as the guarded proof terms. No extra finiteness, positive-clone-count, or nonempty-index assumption is introduced.

The relevant Mathlib interfaces were checked at pinned commit `0df444a360eaa60ab8c11dca51a86af692955474`: `overFin`/`overFinIso`, `chromaticNumber_congr`, `chromaticNumber_le_of_forall_imp`, and `chromaticNumber_eq_iff_colorable_not_colorable`, together with the already reviewed graph and covering helpers. The dependency orientations match the inspected declarations. Actual elaboration, named-guard acceptance, and allowed axiom closure remain the fixed hosted runner's checks.
