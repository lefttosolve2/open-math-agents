import OMAReductions.R_oeis_a109904_R1
import Mathlib

/-!
# Step `oeis-a109904.R1.H1.R1`: split the conjunction into primality and the bound

`H1` of that reduction asserts two independent facts about every sequence value:

    ∀ n : ℕ, 1 ≤ n → (OMA.S_oeis_a109904.a n).Prime ∧ 5 ≤ OMA.S_oeis_a109904.a n

The conclusion is a **conjunction** and splits into its two halves:

* `H1` — `(a n).Prime`: the value is **prime**.
* `H2` — `5 ≤ a n`: the value is **at least five**.

Neither implies the other — a prime can be `2` or `3`, and a number `≥ 5` can be composite — so both carry content. `main` is
`fun n hn => ⟨h1 n hn, h2 n hn⟩`, a constructor application.

**The round-789 kind, on a statement where the two halves are of different types.** There the conjunction was two *bounds* on one quantity
(`2 ≤ zar n ∧ zar n ≤ 5`); here it is a **structural claim** (primality) and a **size claim** (a bound). That difference matters: primality and
size are established by quite different arguments, so the split separates two genuinely different proof obligations rather than two views of
one estimate.

Combined with the bound `5 ≤ a n`, the two halves together say every value is a prime at least five — i.e. an odd prime other than `3`. But
**neither half alone says that**, which is why the split is a real decomposition and not a restatement.

**The fully-qualified name was reproduced.** The statement writes `OMA.S_oeis_a109904.a` in full rather than relying on the `open` line. Both the
`open` and the qualified name appear in the parent, and both are reproduced below — the open makes `a` available, the qualified form in the
statement matches the parent's text exactly (round 730's identifier lesson).

**Round 727–729 / 761 / 778 rules:** not engaged — no existential, no disjunction, no parameter split. The split is on the conclusion's
connective.

**Round 805/807's position rule:** the `∧` here is at the **top level of the conclusion**, not inside a set-builder — which is what
distinguishes this target from the five set-builder memberships the same scan returned (`a335925`, `a248183`, `a248231`, `a095812`, `a095811`,
`a096021`). Those have their `∧` inside `{k | … ∧ …}` and are not conjunction conclusions at all.

Both halves are genuine obligations, so neither branch is empty.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a109904_R1` with `open OMA.S_oeis_a109904`, repeated below
(round 621). **Addressability tested, not inferred**: a new parent (round 748's per-parent rule).

No witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy with full lines read (round 731).
-/

-- Reduction oeis-a109904.R1.H1.R1 of step oeis-a109904.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a109904_R1_H1_R1

open OMA.S_oeis_a109904

/-- Primality of every value. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (OMA.S_oeis_a109904.a n).Prime

/-- The lower bound on every value. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → 5 ≤ OMA.S_oeis_a109904.a n

theorem main : H1 → H2 → OMA.R_oeis_a109904_R1.H1 := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, h2 n hn⟩

end OMA.R_oeis_a109904_R1_H1_R1
