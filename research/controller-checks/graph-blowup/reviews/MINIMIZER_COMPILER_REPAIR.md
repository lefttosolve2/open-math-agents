# Compiler repair after the first PR53 run

## Actual failure and repair scope

The root reported actual Lean failures in run **46377032260**, job **141711576177**, for PR53. The minimizer extension in that run had SHA-256 **5b5f742ac5ed329ff0b4a3411f1a03c1953b6ef26c89cb9a5e41039b9aee1e56**.

This repair changes **only proof bodies** in graph_minimizer_formal/Extension.lean. It does not change any theorem statement, expected-type guard, manifest declaration name, hypothesis, conclusion, structural dependency file, or assembled controller source. The four complete theorem-header strings were compared byte for byte with the saved pre-repair versions. Guard.lean remains SHA-256 **2092207eb7a7131dbe129e80d19f89169f4349fcfd719d1dcee71113f38f6e62**.

The repaired extension is **10,614 bytes**, SHA-256 **a8882af91007981c7581d6dea660cc750a21216d897e192c40c020a86961f359**.

## Four concrete repairs

1. **Unavailable order lemma.** The old final contradiction referenced an unavailable unqualified not_le_of_lt. The replacement composes the strict cardinal inequality with the derived weak inequality using Nat.lt_of_lt_of_le, then applies Nat.lt_irrefl to the resulting self-inequality. The mathematical argument is unchanged.

2. **Colorability transport across graph equality.** The old simp step attempted to pass from the arbitrary-palette Nonempty-coloring theorem to Colorable while rewriting the graph inside its coloring type. The new proof first explicitly unfolds SimpleGraph.Colorable for the comap equivalence. It then uses Eq.mp with congrArg on the *whole colorability equivalence proposition* to transport from the comap graph to G.

3. **Cover transport across graph equality.** The old simp step rewrote under graph-dependent coloring binders. The new proof applies congrArg to the complete literal predicate on a graph: existence of a Fin r indexed independent family, followed by the full coloring/apex cover quantifiers. Equality is oriented from G to the comap graph, so Eq.mp transports the original cover to the left side of finite_independent_color_cover_comap_iff. No source-side predicate alias or extra premise is introduced.

4. **Deleted-vertex/apex-color shadowing.** In local proof statements, the palette binder named a shadowed the deleted vertex a inside a subsequently written subtype. The deleted vertex is now named v0 throughout the isolated-vertex proof, and the local palette binders are named col. The subtype is consistently the original vertex type with v0 deleted. Public theorem binders and all guard bytes remain unchanged.

## Verification status

Static checks passed for exact preservation of all four theorem headers, exact preservation of the guard, and absence of sorry/admit/axiom/unsafe. Independent peer review by verification_setup passed for the repaired bytes, including both equality-transport directions, the variable-scope correction, the natural-order contradiction, and comparison of all four theorem headers against the assembled baseline. The review is saved in REPAIR_INDEPENDENT_REVIEW.md. Actual hosted rechecking is still required.

The earlier static review concerned the old candidate and did not catch these elaboration failures. It is retained as history, not presented as a kernel verdict. The sibling isomorphism-cover and isolated-decomposition repairs are owned by their respective agents; the root will assemble their current versions with this repaired extension before the next run.

