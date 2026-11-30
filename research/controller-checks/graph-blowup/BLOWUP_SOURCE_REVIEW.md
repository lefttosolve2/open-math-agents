# Independent-blowup color-cover helper

Status: **uncompiled candidate**. The directory contains no local Lean execution claim. Run `lake env lean ColorCoverBlowupGuarded.lean` inside the established pinned hosted environment before treating the declarations as verified.

`ColorCoverBlowup.lean` preserves the complete original `ColorCover.lean` byte prefix from `tharunekam/open-math-agents`, commit `6da8ace79d098f3a0f1305c2bdd533a93901227b`, Git blob `4e5756f7173762a8205b1b8f1770e816d27b0173`. It then adds four complementary helpers. `ColorCoverBlowupGuarded.lean` concatenates the candidate with `BlowupGuards.lean.txt`; each new declaration has a fully expanded type guard and an axiom report. File hashes and status are in `SOURCE_AND_STATUS.json`.

The final theorem says that, for a surjection `f : W → V`, an independent color-cover family indexed by `Fin r` exists for `G.comap f` exactly when one exists for `G`. Its cover condition is literally the one in the existing `not_colorable_iff`: every proper `Fin k` coloring and every apex color admit one indexed neighborhood containing representatives of every other color. Neighborhood independence is an additional explicit condition.

The preimage transport chooses a section `s` of `f`. Restricting any coloring of the blowup to `s` gives a proper coloring of `G`; the selected representatives lift through `s` into the full preimages of the original neighborhoods. For image transport, pull any coloring of `G` back through `f`, apply the blowup cover, and project the resulting representatives. Images of independent sets remain independent because any adjacent image pair would have adjacent preimages in the comap graph. This second direction needs no surjectivity.

The generic theorem preserves an arbitrary index type `J`; the finite theorem specializes it to `Fin r`. No finite-vertex, triangle-free, chromatic-number, positive-palette, or positive-clone-count premise is added. In particular, the literal quantified statement handles `k = 0`, `r = 0`, and empty vertex types. Indexed repetitions are permitted, consistently with the existing clone construction.

The work does not assert a catalog solution, an asymptotic bound, or a minimum-cover recurrence. No live worker state, proof target, or remote file was changed. The existing full-neighborhood development is separate.

Static checks completed: original Git blob identity; unchanged source prefix; guarded-file concatenation; four new declarations; four full type guards; four axiom reports; no proof placeholders or unsafe evaluation in the appended source. Actual elaboration, guard acceptance, and axiom closure remain the hosted runner's checks.
