# Hosted compiler repair: graph-isomorphism cover transport

Status: **revised candidate pending hosted rerun**. No local Lean execution occurred.

The parent supplied actual Lean feedback from run `46377032260`, job `141711576177`. In `independent_color_cover_iso_iff`, simplifying with the graph equality changed some graph occurrences but did not transport the dependent coloring binder, so the resulting proposition failed to match the stated cover predicate.

The repair defines a local `P : SimpleGraph V → Prop` containing the complete literal cover proposition. From the graph equality `hcomap`, `congrArg P hcomap` gives equality of the entire propositions. The forward implication transports `P G` to `P (H.comap e)` with `Eq.mpr` before applying the existing comap equivalence. The reverse implication applies that equivalence first and transports its result to `P G` with `Eq.mp`.

This avoids rewriting individual components of a dependent proposition. The theorem statement, assumptions, graph construction, false-twin proof, named guard, and declaration manifest are unchanged.

| File | Previous SHA256 | Revised SHA256 |
|---|---|---|
| `Extension.lean` | `ed541efccb0c29d93f39cf59d2dcd41802743ad3c7375bd5070e3e31f9e21195` | `15c3f8eccdb15716ea7be79bd1d340e98d26078c8e40610eeb349742571403ce` |
| `Source.lean` | `c6b50ca5ae2c0f05c661121b2a5b5acf73ebea8dea8f1b2140eb57f96d27d1f5` | `5e44777b3109553189c57eb5116ceae34223c65f12c687ace47def53a6d865fe` |

The unchanged guard SHA256 is `98b7d166ccf34f470851873b0664c606e0bc73331ba8b0e21c78c0bfa288d7f9`; the unchanged declaration manifest SHA256 is `ffc185c4d62a0fb0431f2dcc4dedf8dfe008c9f7c0662d9460b6f5c77f096f3a`. The complete initial 19,959-byte source prefix remains unchanged at SHA256 `1450ef0ca3a539369ca418b0f908b619ee33d7e9f856964cd4f6a7703bf64a99`.

Only the assigned twins extension, its full-source reconstruction, status metadata, and this repair note were updated. The controller's assembled source was not edited. Prior static review remains evidence of the reviewed mathematical argument, not evidence that the earlier proof elaborated.
