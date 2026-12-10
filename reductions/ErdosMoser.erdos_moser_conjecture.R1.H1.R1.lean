import OMAReductions.R_ErdosMoser_erdos_moser_conjecture_R1
import Mathlib

/-!
# Step `ErdosMoser…conjecture.R1.H1.R1`: split the conclusion into its two components

`H1` of that reduction is the Erdős–Moser conclusion:

    ∀ k m : ℕ, 0 < k → 0 < m → Odd k → ErdosMoser.powerSum k m = m ^ k → k = 1 ∧ m = 3

The conclusion is a **conjunction** and splits into its two halves:

* `H1` — `k = 1`: the exponent is one.
* `H2` — `m = 3`: the base is three.

Neither implies the other, and `main` is `fun k m hk hm hod hsum => ⟨h1 k m hk hm hod hsum, h2 k m hk hm hod hsum⟩` — a constructor application
over five shared hypotheses.

**This is the most mathematically substantial conjunction split in the lane.** Rounds 789 and 814 split conjunctions whose halves were two bounds or
a bound and a primality; here the halves are the **two coordinates of the solution** to an exponential Diophantine equation. The Erdős–Moser
conjecture asks whether `1 + 3 + … + (m-1) = m^k` has any solution with `k > 1`, and the statement's conclusion `k = 1 ∧ m = 3` says the only
solution is `(1, 3)` — the classical `1 + 2 = 3`.

So the two branches correspond to two genuinely different exclusions:
* `H1` rules out every **even exponent** (given `Odd k`, that means ruling out `k = 1` as the only survivor — the branch asserts exactly that).
* `H2` rules out every **base other than three**.

A proof of the full conjecture would establish both, and neither would help with the other.

**All five hypotheses are repeated in both branches**, since the split is on the conclusion's connective (rounds 754, 760, 782, 785, 786). Dropping
any — particularly `Odd k`, which is what makes the exponent condition sharp — would make `main` unprovable.

**The depth-0 filter that selected this target.** Round 814 established that the connective must occur at parenthesis depth 0 of the conclusion;
implementing that reduced the candidate pool from **54 to 24**, discarding exactly the set-builder memberships (`{k | … ∧ …}`) that are not
conjunction conclusions. This target came from the corrected scan, so the filter's first use produced a usable candidate rather than a
rejection — the same outcome as round 806's corrected predicate scan.

**Round 727–729 / 761 / 778 rules:** not engaged — no existential, no disjunction, no parameter split.

Both halves are genuine obligations, so neither branch is empty.

**Rules checked before writing:** parent declares `namespace OMA.R_ErdosMoser_erdos_moser_conjecture_R1` with **no `open` line** (verified by
grep, round 621), and the statement uses `ErdosMoser.powerSum` fully qualified — reproduced as written. **Addressability tested, not inferred**:
a new parent (round 748's per-parent rule).

No witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of the five-hypothesis chain with full lines read
(round 731) — the hypotheses appear as `0 < k`, `0 < m`, `Odd k`, `powerSum k m = m ^ k`, and that order was preserved.
-/

-- Reduction ErdosMoser.erdos_moser_conjecture.R1.H1.R1 of step ErdosMoser.erdos_moser_conjecture.R1.H1
-- Credit: @thread3d

namespace OMA.R_ErdosMoser_erdos_moser_conjecture_R1_H1_R1

/-- The exponent component: `k = 1`. -/
def H1 : Prop :=
  ∀ k m : ℕ, 0 < k → 0 < m → Odd k → ErdosMoser.powerSum k m = m ^ k → k = 1

/-- The base component: `m = 3`. -/
def H2 : Prop :=
  ∀ k m : ℕ, 0 < k → 0 < m → Odd k → ErdosMoser.powerSum k m = m ^ k → m = 3

theorem main : H1 → H2 → OMA.R_ErdosMoser_erdos_moser_conjecture_R1.H1 := by
  intro h1 h2 k m hk hm hod hsum
  exact ⟨h1 k m hk hm hod hsum, h2 k m hk hm hod hsum⟩

end OMA.R_ErdosMoser_erdos_moser_conjecture_R1_H1_R1
