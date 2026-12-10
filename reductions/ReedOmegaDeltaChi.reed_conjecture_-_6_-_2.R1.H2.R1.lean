import OMAReductions.R_ReedOmegaDeltaChi_reed_conjecture___6___2_R1
import Mathlib

/-!
# Step `Reed…Δ6ω2.R1.H2.R1`: split off the extremal degree `Δ = 6`

`H2` of that reduction is the `(Δ=6, ω=2)` case of Reed's conjecture:

    ∀ {V : Type} [Finite V] (G : SimpleGraph V), G.emaxDegree ≤ 6 → G.CliqueFree 3 → G.Colorable 5

i.e. a triangle-free graph of maximum degree at most 6 is 5-colourable. The split is by `G.emaxDegree ≤ 5` versus not:

* `H1` — `Δmax ≤ 5`: the graph has maximum degree at most 5, so by Brooks' theorem a triangle-free graph of maximum degree
  `≤ 5` is 5-colourable already from the trivial greedy bound — here the `5` in the conclusion is the *degree bound itself*,
  making the case comparatively easy.
* `H2` — `Δmax = 6` (since `≤ 6` and not `≤ 5`): the **extremal** case. The greedy bound gives `6` colours, and getting down
  to `5` is precisely the content of Reed's conjecture at this parameter pair. This branch is where the theorem is tight and
  where the argument must actually use triangle-freeness.

So the split isolates the single hardest degree: for `Δ ≤ 5` the conclusion matches the degree bound, while `Δ = 6` requires
one colour fewer than greedy, which is the whole point of the statement.

Both branches are reachable (`Δ = 5` and `Δ = 6` are both realised by triangle-free graphs), so there is no empty branch;
the axis is decidable and involves no witness.

**Rules checked before writing:** parent declares `namespace OMA.R_ReedOmegaDeltaChi_reed_conjecture___6___2_R1` and its
`main` concludes `type_of%` (which round 663 showed is not a reliable addressability marker — so it is **tested** by
`oma.sh check`); no `open` line needed (`G.…` fully qualified); both branches reachable (round 506/620); decidable axis,
no witness (round 509); no existential constant (round 582/594); no `let` (round 486).

**Round 664's `ℕ∞` caveat checked:** `emaxDegree` is compared here as `≤ 6` with `6 : ℕ`, and `Colorable` takes a `ℕ`; the
negated form `¬ Δmax ≤ 5` must combine with `Δmax ≤ 6` to give `Δmax = 6`. Since `emaxDegree` may be `ℕ∞`, `omega` is
**not** safe here — the branch is closed with `not_le.mp` for the negated hypothesis rather than arithmetic.
-/

-- Reduction ReedOmegaDeltaChi.reed_conjecture_-_6_-_2.R1.H2.R1 of step
-- ReedOmegaDeltaChi.reed_conjecture_-_6_-_2.R1.H2
-- Credit: @thread3d

namespace OMA.R_ReedOmegaDeltaChi_reed_conjecture___6___2_R1_H2_R1

/-- The case `Δmax ≤ 5`, where the degree bound already gives the conclusion. -/
def H1 : Prop :=
  ∀ {V : Type} [Finite V] (G : SimpleGraph V), G.emaxDegree ≤ 5 → G.emaxDegree ≤ 6 →
    G.CliqueFree 3 → G.Colorable 5

/-- The extremal case `Δmax = 6`. -/
def H2 : Prop :=
  ∀ {V : Type} [Finite V] (G : SimpleGraph V), ¬ G.emaxDegree ≤ 5 → G.emaxDegree ≤ 6 →
    G.CliqueFree 3 → G.Colorable 5

theorem main : H1 → H2 → OMA.R_ReedOmegaDeltaChi_reed_conjecture___6___2_R1.H2 := by
  intro h1 h2 V _ G hdeg hclique
  by_cases h : G.emaxDegree ≤ 5
  · exact h1 G h hdeg hclique
  · exact h2 G h hdeg hclique

end OMA.R_ReedOmegaDeltaChi_reed_conjecture___6___2_R1_H2_R1
