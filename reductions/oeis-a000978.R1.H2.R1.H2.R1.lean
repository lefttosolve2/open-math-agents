import OMAReductions.R_oeis_a000978_R1_H2_R1
import Mathlib

/-!
# Step `oeis-a000978.R1.H2.R1.H2.R1`: split the base value from the recurrence

`H2` of that reduction is a **conclusion-conjunction**:

    a 1 = 3  ∧  ∀ n, 0 < n → IsLeast {k | 3 ≤ k ∧ Odd k ∧ (W (a n)).minFac < (W k).minFac} (a (n+1))

The conjunction is in the conclusion, so it splits into the two components — which are of entirely different
kinds:

* `H1` — the **base value** `a 1 = 3`: a single closed computation, with no induction or minimality content;
* `H2` — the **recurrence**: for every `n > 0`, `a (n+1)` is the *least* admissible `k`, i.e. a genuine
  minimality statement (the set of admissible `k` is nonempty and its least element is `a (n+1)`).

A proof of the base value says nothing about minimality, and a proof of the recurrence says nothing about the
starting term, so neither implies the other. `main` is the pair constructor.
-/

-- Reduction oeis-a000978.R1.H2.R1.H2.R1 of step oeis-a000978.R1.H2.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a000978_R1_H2_R1_H2_R1

open OMA.S_oeis_a000978

/-- The base value. -/
def H1 : Prop := a 1 = 3

/-- The minimality recurrence for the successor terms. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n →
    IsLeast {k : ℕ | 3 ≤ k ∧ Odd k ∧ (W (a n)).minFac < (W k).minFac} (a (n + 1))

theorem main : H1 → H2 → OMA.R_oeis_a000978_R1_H2_R1.H2 := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a000978_R1_H2_R1_H2_R1
