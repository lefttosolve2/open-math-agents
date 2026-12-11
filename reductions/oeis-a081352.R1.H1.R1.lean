import OMAReductions.R_oeis_a081352_R1
import Mathlib

/-!
# Step `oeis-a081352.R1.H1.R1`: split the biconditional into its two directions

`H1` of that reduction characterises the preservation predicate by a threshold comparison:

    ∀ n : ℕ, 4 ≤ n → ∀ D : ℕ, 0 < D → (preserves n D ↔ threshold n ≤ D)

The conclusion is a **biconditional** under `∀ n`, `4 ≤ n`, `∀ D`, `0 < D`, so the split gives

* `H1` — forward: `preserves n D → threshold n ≤ D`.
* `H2` — backward: `threshold n ≤ D → preserves n D`.

`main` is `intro h1 h2 n h4 D hD; exact ⟨h1 n h4 D hD, h2 n h4 D hD⟩`.

**This is the third family where a `↔`-headed target was worth attempting.** Rounds 935/936 found all four free biconditionals in the earlier sample refused — but that sample was
drawn from fresh families. Here the parent's **`H2` was filed at round 968 and `H3` at 964**, so per-parent addressability is established, and the `↔` seam is open in this family
even though it closed elsewhere.

> A seam's availability is per-parent, not global. Round 936's conclusion ("the `↔` seam is closed") was correct for the families it sampled and wrong as a general claim.

That is the constructive per-parent rule (round 968) applied to a *split kind* rather than to a family: the parent's addressability transfers, and with it, kinds that failed
elsewhere.

**The hypothesis order `4 ≤ n` then `∀ D, 0 < D →`** — the two binders are independent, and `D` is bound inside the scope of `n`. So `n` and `D` are both split-eligible (round 963's
nesting criterion), and `n` was chosen because it appears in both sides of the biconditional (`preserves n D` and `threshold n`).

**Two free variables, but only one usable axis.** `D` has the bound `0 < D` (strict, floor `1`) and appears in both sides too. Round 873's informativeness criterion: `n` appears
inside a *function application* (`threshold n`) on the right side, whereas `D` appears only as a bare argument on the right. So `n` is the structurally deeper variable, and the
split on it isolates the base case of the threshold function.

**`4 ≤ n` again** — the bound whose provenance lives in `H3`'s expression (`n - 3` three times), as established at round 968.

Both branches substantive. Round 980's unused-hypothesis check passes (parameter peel, both branches used).

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a081352_R1` with one `open`; repeated (round 621). Namespace convention verified by the check (round 856).
**Occupancy verified per path** against the refreshed 29,412-path set.
-/

-- Reduction oeis-a081352.R1.H1.R1 of step oeis-a081352.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a081352_R1_H1_R1

open OMA.S_oeis_a081352

/-- Forward: preservation implies the threshold bound. -/
def H1 : Prop := ∀ n : ℕ, 4 ≤ n → ∀ D : ℕ, 0 < D → (preserves n D → threshold n ≤ D)

/-- Backward: the threshold bound implies preservation. -/
def H2 : Prop := ∀ n : ℕ, 4 ≤ n → ∀ D : ℕ, 0 < D → (threshold n ≤ D → preserves n D)

theorem main : H1 → H2 → OMA.R_oeis_a081352_R1.H1 := by
  intro h1 h2 n h4 D hD
  exact ⟨h1 n h4 D hD, h2 n h4 D hD⟩

end OMA.R_oeis_a081352_R1_H1_R1
