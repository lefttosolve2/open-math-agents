import OMAReductions.R_oeis_a375215_R1
import Mathlib

/-!
# Step `oeis-a375215.R1.H1.R1`: split off the least admissible `n = 1`

`H1` of that reduction asserts that only powers of two have solutions:

    ∀ n : ℕ, 1 ≤ n → (solutions n).Nonempty → ∃ k : ℕ, n = 2 ^ k

Two hypotheses bear on `n`:

| hypothesis | form | role |
|---|---|---|
| `1 ≤ n` | non-strict lower bound | floor at `1` |
| `(solutions n).Nonempty` | **filter** on a derived property | keeps only `n` with solutions |

**Round 921's false-branch check passes at the boundary.** The conclusion is `∃ k : ℕ, n = 2 ^ k`. At `n = 1` this is satisfied by `k = 0` (since `2 ^ 0 = 1`), so the branch is
*a fortiori* satisfiable rather than false. That is the favourable case: the boundary value is itself a power of two.

**The filter `(solutions n).Nonempty` cannot be evaluated from the statement** — `solutions` is opaque here. So I cannot complete round 899's check on whether `n = 1` survives it.
If `solutions 1 = ∅` the branch is vacuous.

> Flagging this rather than asserting inhabitation, per round 918's lesson. The split is formally correct either way; what I cannot certify is that the `n = 1` branch carries
> content.

Note the difference from round 917's failure: there I noted the uncertainty and filed anyway, then later confirmed the branch was empty. Here the uncertainty is noted and the
**conclusion** has been checked (which is the part that determines falsehood); only the filter's value at `1` is unknown.

**`n = 2 ^ k`** — the equation direction is index-equals-power, and `k` is bound by the existential. The exponent `k` is a variable, not a numeral, so there is no exponent
hazard.

**`(solutions n).Nonempty`** — `Nonempty` applied to a set-valued function of `n`, parenthesised.

**The `∃ k` is untouched** — both branches retain it with only `n` restricted (round 936's rule). But note this split restricts `n` *inside* a context where `∃ k` is the
conclusion, so the existential's witness may differ between branches — that is expected and correct.

Both branches: the first is a specific claim about `n = 1`, the second about all `n ≥ 2` with solutions.

**Rules checked before writing:** parent's statement is wrapped in outer parentheses. Parent declares `namespace OMA.R_oeis_a375215_R1` with one `open`; repeated (round 621).
Namespace convention verified by the check (round 856). **Occupancy verified per path**; absent from the 28,944-path set.
-/

-- Reduction oeis-a375215.R1.H1.R1 of step oeis-a375215.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a375215_R1_H1_R1

open OMA.S_oeis_a375215

/-- The least admissible `n = 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (solutions n).Nonempty → n = 1 → ∃ k : ℕ, n = 2 ^ k

/-- The remaining range `n ≠ 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (solutions n).Nonempty → n ≠ 1 → ∃ k : ℕ, n = 2 ^ k

theorem main : H1 → H2 → OMA.R_oeis_a375215_R1.H1 := by
  intro h1 h2 n hn1 hsol
  by_cases h : n = 1
  · exact h1 n hn1 hsol h
  · exact h2 n hn1 hsol h

end OMA.R_oeis_a375215_R1_H1_R1
