import OMAReductions.R_Erdos1052_erdos_1052_R8_H2_R2_H4_R1
import Mathlib

/-!
# Step `Erdos1052…R8.H2.R2.H4.R1.H1.R1`: split the biconditional into its two directions

`H1` of that reduction characterises unitary perfect numbers by a product identity:

    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n ↔
      0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

The conclusion is a **biconditional** under a `∀ n`, so the split decomposes it into

* `H1` — the **forward** direction: `IsUnitaryPerfect n → (0 < n ∧ ∏ … = 2 * n)`.
* `H2` — the **backward** direction: `(0 < n ∧ ∏ … = 2 * n) → IsUnitaryPerfect n`.

`main` is `intro h1 h2 n; exact ⟨h1 n, h2 n⟩` — `Iff.intro` under the quantifier.

**This is the round-775–784 kind: a biconditional split.** It is legitimate because `↔` is at the **head of the conclusion** (under the `∀ n`), which is depth 0 in the sense
that matters — the connective being split is the one being *proved*.

**The two directions are genuinely different obligations:**

| direction | premise | conclusion |
|---|---|---|
| forward | a named predicate `IsUnitaryPerfect n` | a **conjunction** (`0 < n ∧ ∏ … = 2 * n`) |
| backward | that conjunction | the predicate |

So the forward branch must *derive* a conjunction, and the backward branch must *use* one. That asymmetry is the round-931 distinction in a new place: a conjunction in
conclusion position is proved, a conjunction in hypothesis position is used — and here both roles appear, one per direction of the same biconditional.

> The `∧` inside the biconditional is in **hypothesis position for one direction and conclusion position for the other**. Neither is a splittable conjunction for *this*
> reduction, because this reduction splits the `↔` first.

**The `∧` was a false positive in my scans for exactly this reason** — it is a real conjunction, at depth 0 of one side of the `↔`, but not the head of the conclusion.

**The product `∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)`** is reproduced exactly — big-operator with `∈` binder, parenthesised body, and `n.factorization p` as the
exponent.

**`Erdos1052.IsUnitaryPerfect` is written fully qualified** — the parent's `open` set was verified, and the name is qualified in the parent's own text.

Both directions substantive: neither is derivable from the other, and neither is vacuous.

**Rules checked before writing:** parent declares `namespace OMA.R_Erdos1052_erdos_1052_R8_H2_R2_H4_R1`; `open` verified by grep and repeated (round 621). Namespace
convention verified by the check (round 856). **Occupancy verified per path**; absent from the 28,944-path set. No `let`, no `∀ᶠ`; verbatim copy with full lines read.
-/

-- Reduction Erdos1052.erdos_1052.R8.H2.R2.H4.R1.H1.R1 of step Erdos1052.erdos_1052.R8.H2.R2.H4.R1.H1
-- Credit: @thread3d

namespace OMA.R_Erdos1052_erdos_1052_R8_H2_R2_H4_R1_H1_R1

/-- Forward: unitary perfect implies the product identity. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

/-- Backward: the product identity implies unitary perfect. -/
def H2 : Prop :=
  ∀ n : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
    Erdos1052.IsUnitaryPerfect n

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R8_H2_R2_H4_R1.H1 := by
  intro h1 h2 n
  exact ⟨h1 n, h2 n⟩

end OMA.R_Erdos1052_erdos_1052_R8_H2_R2_H4_R1_H1_R1
