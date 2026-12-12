import OMAStatements.S_mo_393440

-- Problem: Sets of symbols contained in contiguous substrings
-- Upstream: formal-conjectures statements/mo-393440.lean:0 (declaration OMA.S_mo_393440.main)
-- Credit: @Morseo (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-
Each case `best m n` is a supremum over the finitely many strings
`Fin n → Fin m` (at most `4^4 = 256` of them, filtered to the surjective
ones), and `subsets` is a `Finset.image` over the at most
`(n + 1)^2 ≤ 25` contiguous substrings.  Every definition involved is
computable, so the whole closed statement admits a `Decidable` instance
whose value the elaborator computes; `decide` discharges the goal with a
kernel-checked proof (no `native_decide`, no axioms).

Sanity anchors (checked by hand before running `decide`):
* `best 1 1 = 2`: the only string is `[a]`; its substring symbol sets are
  `∅` and `{a}`.
* `best 2 2 = 4`: for `s = [a, b]` the four substrings `∅`, `s[0..1)`,
  `s[1..2)`, `s[0..2)` give the four distinct sets `∅`, `{a}`, `{b}`,
  `{a, b}`, and no string over a 2-element alphabet can have more than
  `2^2 = 4` distinct symbol sets.
-/
set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_393440.main := by
  decide
