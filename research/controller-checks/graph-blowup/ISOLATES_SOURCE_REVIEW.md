# Isolated-vertex helper review

## Status

**Uncompiled candidate.** This local package adds a generic color-cover helper; it does not claim a catalog theorem or modify a worker. No remote writes or local Lean execution have been performed by the author.

The entire 13,807-byte blow-up source is preserved as an exact prefix, SHA-256 **0c84767f7bcbf9545ec89d5ff7f96fb7ccb1cc1ac167185104317946583ea2ba**. The original 8,743-byte ColorCover.lean source is also preserved as an exact prefix. Its source is the same-repository immutable file at commit **6da8ace79d098f3a0f1305c2bdd533a93901227b**, Git blob **4e5756f7173762a8205b1b8f1770e816d27b0173**. The original source path and every new-file hash are recorded in SOURCE_AND_STATUS.json.

## Exact construction and result

The graph **isolatedExtension G W** has vertex type \(V\oplus W\). Two original vertices are adjacent precisely when their original vertices are adjacent in \(G\). Every vertex of the form \(\mathrm{Sum.inr}(w)\) is isolated.

Four new theorems are provided:

1. **independent_color_cover_add_isolates** transports an independent covering family \(I:J\to\mathcal P(V)\) by images under Sum.inl.
2. **independent_color_cover_remove_isolates** transports a family in \(V\oplus W\) by preimages under Sum.inl.
3. **independent_color_cover_isolates_iff** proves existence of an independent covering family is equivalent for the same arbitrary index type \(J\).
4. **finite_independent_color_cover_isolates_iff** specializes to \(J=\mathrm{Fin}(r)\), preserving every feasible finite clone count.

The condition is written out in every type:

\[
\forall\text{ proper }k\text{-colorings }c,\ \forall a\in\mathrm{Fin}(k),\
\exists j,\ \forall b\ne a,\ \exists x\in I_j,\ c(x)=b.
\]

Independence is a separate retained conjunct. No nonempty palette, nonempty graph, finite vertex type, finite index type, triangle-freeness, or chromatic-number assumption is inserted.

## Proof audit

The forward direction restricts any coloring of the extended graph to original vertices. The original cover then provides witnesses, which lift via Sum.inl. Image sets remain independent because original adjacency is definitionally unchanged.

The reverse direction starts with a proper original coloring and the particular apex color \(a\). It extends the coloring by assigning **a to every isolated vertex**. The graph definition makes this coloring proper. A required witness of color \(b\ne a\) cannot be an isolated vertex, so it lies in the preimage family. Restriction preserves independence.

This explicitly handles \(k=0\): the universally quantified \(a:\mathrm{Fin}(0)\) cannot exist, so the cover condition is vacuous. The proof does not select an unconditional palette member or introduce \(0<k\).

The existential equivalence preserves the original index type, and the final theorem is its literal Fin r specialization. There is no minimization or empty-infimum assumption.

## Guard and verification boundary

Guard.lean is appended after Source.lean by the helper verifier. It declares four named theorems with full expanded expected types and references the four source declarations. declaration_manifest.json maps each source theorem to its named guard.

Static checks verified exact source prefixes, four appended theorem declarations, and absence of sorry/admit/axiom/unsafe in the appended block. Actual elaboration, independent guard execution, and axiom reports remain required before the candidate is treated as kernel verified.

Independent semantic/static API review by verification_setup passed for Source SHA-256 **1450ef0ca3a539369ca418b0f908b619ee33d7e9f856964cd4f6a7703bf64a99** and Guard SHA-256 **e330d171526fa50c94f6a60a95bf744ad72d085eb53148b49c572019834a358d**, with no changes proposed. The review specifically checked the definitional reduction of original adjacency, the Sum.inr coloring branch reducing to the apex color, the direction of the inequality contradiction, empty palette/index cases, and the implicit/explicit binder order in all four guards. This is not a compilation verdict.

The ordinary proof and the independent strict-domination counterexample are documented in the sibling next_target_handoff/W02_COMPLEMENTARY_AUDIT.md. This isolated-vertex result does not settle the open asymptotic Erdős 1013 obligation.

