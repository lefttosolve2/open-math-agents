import OMAReductions.R_Erdos1052_erdos_1052_R12_H3_R1
import Mathlib

/-!
# Step `Erdos1052…R12.H3.R1.H1.R1`: split the biconditional into its two directions

`H1` of that reduction characterises the unitary perfect numbers:

    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n ↔
      0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

The conclusion is a **biconditional** and splits into its two directions:

* `H1` — `IsUnitaryPerfect n → 0 < n ∧ ∏ … = 2 * n`: the **forward** direction. From the predicate, derive positivity **and** the product
  identity — a conjunction, so this branch must establish two facts.
* `H2` — `0 < n ∧ ∏ … = 2 * n → IsUnitaryPerfect n`: the **backward** direction. From the numeric conditions, derive the predicate.

Neither implies the other; `main` is `fun n => ⟨h1 n, h2 n⟩`.

**Round 778's precondition satisfied.** The `↔` is at the top of the conclusion, directly under the `∀ n`, with no existential scoping over
it. So the two branches need no shared witness and the decomposition is the pure constructor application.

**The two directions differ in shape.** `H1` concludes a **conjunction** (positivity and the product identity); `H2` concludes an opaque
predicate from a conjunction hypothesis. So the asymmetry is the reverse of round 777's: there the *backward* direction carried the
conjunction, here the *forward* one does. That is a consequence of where the conjunction sits relative to the `↔`, and it means the two
branches are discharged by different kinds of argument — one by `⟨·, ·⟩` internally, the other by unfolding a definition.

**The `open … hiding` line must be reproduced.** The parent carries

    open OMA.R_Erdos1052_erdos_1052_R12 hiding H1 H2 H3 main

which opens the grandparent namespace **while hiding** the names `H1`, `H2`, `H3`, `main`. That hiding is essential: without it, this file's
own `H1`/`H2`/`main` would be ambiguous or shadowed, and the statement's `Erdos1052.IsUnitaryPerfect` would still resolve but the
namespace's own `H1` could capture references. Reproducing the `hiding` clause is a round-621 case with teeth — dropping it would break
the file, and it is the only `open … hiding` in the lane's history so far.

**Round 727–729 / 761 rules:** not engaged — connective decomposition, no split variable, no disjunction split.

Both directions are genuine obligations, so neither branch is empty.

**Rules checked before writing:** parent declares `namespace OMA.R_Erdos1052_erdos_1052_R12_H3_R1`; carries **`open scoped BigOperators`**,
**`open Finset`**, and **`open OMA.R_Erdos1052_erdos_1052_R12 hiding H1 H2 H3 main`** — all three repeated below (round 621). The scoped
`BigOperators` is needed for `∏`, the `Finset` open for `primeFactors` and `factorization`, and the hiding-open for the predicate.

**Addressability tested, not inferred**: a new parent (round 748's per-parent rule).

No witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of `Erdos1052.IsUnitaryPerfect n ↔ 0 < n ∧ ∏ p ∈
n.primeFactors, (1 + p ^ n.factorization p) = 2 * n` with full lines read (round 731) — note the parenthesisation `(1 + p ^ …)` and the
`= 2 * n` with the factor `2` on the **left** of the multiplication.
-/

-- Reduction Erdos1052.erdos_1052.R12.H3.R1.H1.R1 of step Erdos1052.erdos_1052.R12.H3.R1.H1
-- Credit: @thread3d

namespace OMA.R_Erdos1052_erdos_1052_R12_H3_R1_H1_R1

open scoped BigOperators
open Finset
open OMA.R_Erdos1052_erdos_1052_R12 hiding H1 H2 H3 main

/-- The forward direction: the predicate yields positivity and the product identity. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

/-- The backward direction: the numeric conditions yield the predicate. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    Erdos1052.IsUnitaryPerfect n

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R12_H3_R1.H1 := by
  intro h1 h2 n
  exact ⟨h1 n, h2 n⟩

end OMA.R_Erdos1052_erdos_1052_R12_H3_R1_H1_R1
