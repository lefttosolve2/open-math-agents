import OMAReductions.R_oeis_a186254_R1
import Mathlib

/-!
# Step `oeis-a186254.R1.H2.R1`: split off the boundary index `n = 1`

`H2` of that reduction asserts that a vanishing condition on `u 2 n` forces `2n + 1` to be prime:

    ∀ n : ℕ, 1 ≤ n → u 2 n = 0 → (2 * n + 1).Prime

The split is by `n = 1` versus `1 < n`:

* `H1` — `n = 1`: then `2n + 1 = 3`, and the claim is that whenever `u 2 1 = 0` the number `3` is prime — the conclusion holds
  unconditionally at this index, so the branch is a single trivial instance (and `3` is indeed prime).
* `H2` — `1 < n`: the general range, where `2n + 1 ≥ 5` and the primality claim has to be derived from the vanishing
  condition rather than holding automatically.

**On the choice of axis — a deliberate fallback.** The hypothesis `u 2 n = 0` is an **opaque** predicate: nothing in the
statement reveals which `n` satisfy it, so the admissible set
`{n | 1 ≤ n ∧ u 2 n = 0}` cannot be read off syntactically and its least element cannot be computed here. Round 686
established that a legible restrictive hypothesis is the preferred axis source precisely because its extension is visible;
where the hypothesis is opaque, as here (and as at round 688), the numeric range boundary is the sound alternative. The two
branches are propositions over ranges, so neither depends on the vanishing condition being satisfiable at all — no round-506
risk.

Both branches are nonempty as index ranges (`n = 1` and `n = 2`), so the split is sound; `n = 1` is genuinely the boundary
of `1 ≤ n`.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a186254_R1`; its `open OMA.S_oeis_a186254` is
repeated below (round 621 — `u` is used unqualified); both branches nonempty (round 506/620); decidable axis, no witness
(round 509); no existential constant (round 582/594); no `let` (round 486).

**Verbatim copy** of `1 ≤ n → u 2 n = 0 → (2 * n + 1).Prime` (rounds 668–669), including `u 2 n` with its two arguments;
free-target check with content deduplication (round 681).
-/

-- Reduction oeis-a186254.R1.H2.R1 of step oeis-a186254.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a186254_R1_H2_R1

open OMA.S_oeis_a186254

/-- The boundary index `n = 1`, where `2n + 1 = 3`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → u 2 n = 0 → n = 1 → (2 * n + 1).Prime

/-- The general range `1 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → u 2 n = 0 → n ≠ 1 → (2 * n + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a186254_R1.H2 := by
  intro h1 h2 n hn hv
  by_cases h : n = 1
  · exact h1 n hn hv h
  · exact h2 n hn hv h

end OMA.R_oeis_a186254_R1_H2_R1
