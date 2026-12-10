import OMAReductions.R_oeis_a360930_R1
import Mathlib

/-!
# Step `oeis-a360930.R1.H1.R1`: split the conjunction into its two halves

`H1` of that reduction is a **depth-0 conjunction** of a closed fact and a bounded universal:

    ¬ Expressible 772277 ∧
      ∀ n : ℕ, n % 2 = 1 → 772277 < n → n ≤ 772299 → Expressible n

* `H1` — `¬ Expressible 772277`: a **closed** claim about one specific number. It says `772277` is not expressible, and it mentions no variables.
* `H2` — the bounded universal: every odd `n` in `(772277, 772299]` is expressible.

Neither implies the other — the first is about one value, the second about a range — and `main` is `intro h1 h2; exact ⟨h1, h2⟩`, a bare constructor application.

**The conjunction is at depth 0 of the conclusion** (round 814's rule), so the split is legitimate. This is the round-789/814/815 kind, and the quality rung is high: the two
halves are of **different kinds** — a point claim and a range claim — which is rung 3 on the ladder established at round 819.

**The first conjunct is closed, and that does not block the split.** Round 807/870 established that a *closed statement* has no axis — but here the closed fact is one
**conjunct** of a larger claim, not the whole conclusion. Splitting a conjunction whose first half happens to be closed is fine, because the second half supplies the
content and `main` only pairs them. So the closed-statement limit is about what can be *split*, not about what can be *a branch*.

That is a distinction worth recording: **a closed proposition cannot be decomposed, but it can be a branch.**

**`772277` appears in both conjuncts** — as the closed subject and as the lower bound of the range. `772299` appears only in the second as the upper bound. Three
distinct six-digit numerals in the statement (`772277`, `772299`) with `772277` repeated, so the pair must be read positionally: a transposition of `772277`/`772299`
would compile and state a different claim about a different number.

**The range is `(772277, 772299]`** — strict lower, non-strict upper — with the parity condition `n % 2 = 1` on top. Its least admissible `n` would be `772279` (since
`772278` is even); not needed here since the split is on the *conjunction*, not on `n`.

**Occupancy verified per path**: absent from the 28,705-path set (noting that set predates rounds 878–883, so recent files are not in it — a staleness limitation recorded
this round).

Both halves are genuine obligations, so neither branch is empty.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a360930_R1` with `open OMA.S_oeis_a360930`, repeated below (round 621 — `Expressible`
unqualified). Namespace convention verified by the check (round 856). **Addressability**: this parent's `H2` was reduced at round 872, so per round 748's per-parent rule
`H1` is classifiable without a test — but the parent's `oma.sh check` provides it anyway. No `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of both conjuncts.
-/

-- Reduction oeis-a360930.R1.H1.R1 of step oeis-a360930.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a360930_R1_H1_R1

open OMA.S_oeis_a360930

/-- The closed conjunct: `772277` is not expressible. -/
def H1 : Prop := ¬ Expressible 772277

/-- The range conjunct: every odd `n` in `(772277, 772299]` is expressible. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 2 = 1 → 772277 < n → n ≤ 772299 → Expressible n

theorem main : H1 → H2 → OMA.R_oeis_a360930_R1.H1 := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a360930_R1_H1_R1
