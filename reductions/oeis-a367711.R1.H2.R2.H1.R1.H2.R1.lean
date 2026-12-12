import OMAReductions.R_oeis_a367711_R1_H2_R2_H1_R1
import Mathlib

/-!
# Step `oeis-a367711…H1.R1.H2.R1`: split off the boundary `n = 8`

`H2` of that reduction bounds the sum of prime factors of `a n` from below `n`:

    ∀ n : ℕ, 8 ≤ n → sopfr (a n) < n

The hypothesis `8 ≤ n` makes `n = 8` the smallest admissible index, so the split is by `n = 8` versus `n ≠ 8`:

* `H1` — `n = 8`: the claim is the single inequality `sopfr (a 8) < 8` — one concrete comparison at the left endpoint of the tail.
* `H2` — `n ≠ 8`, so `n ≥ 9`: the remaining tail — the substantive claim.

**The siblings meet exactly at `8`.** Round 766's `H1` covered `1 ≤ n < 8`, i.e. `[1, 7]`; this covers `8 ≤ n`. Together they cover every
`n ≥ 1` with no gap and no overlap — the cleanest complement pair in the log, since the two boundary conditions (`n < 8` and `8 ≤ n`) are
literal negations of one another.

That exactness is worth contrasting with rounds 763/764 and 765/766, where the two siblings' ranges also partitioned but with the
boundaries written in different forms (`n ≤ 20` versus `20 < n`). Here it is `n < 8` versus `8 ≤ n`, which is the *strict/non-strict*
form of the same cut rather than the numeral-plus-successor form — so the split point `8` is written directly in this statement rather than
derived as a successor.

**Round 761's refined rule satisfied**: the conclusion `sopfr (a n) < n` is a comparison, and splitting at `n = 8` leaves
`sopfr (a 8) < 8` to be established by evaluating `a`. It is neither a disjunction over admissible values nor an equality to a numeral.

**Round 696/721 check:** the conclusion predicate is `sopfr (a n) < n`. Neither branch's hypotheses mention `sopfr` or `a` (they are
`8 ≤ n` and `n = 8`). The split fixes `n` but the comparison must still be computed. No `P → P`.

**Round 727–729 positional rule:** no existential, unconstrained.

Both branches are nonempty (`n = 8` and `n = 9`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a367711_R1_H2_R2_H1_R1`; its `open OMA.S_oeis_a367711` is
repeated below (round 621 — `a` and `sopfr` are used unqualified). **Addressability needed no test**: round 766 established this parent
is addressable via its `H1`, and round 748's per-parent rule classifies `H2` as well.

Decidable axis, no witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; single-relation conclusion (round 740);
verbatim copy of `8 ≤ n → sopfr (a n) < n` with full lines read (round 731) — note `sopfr (a n)` is a composition (round 763's finding),
not `sopfr n` or `sopfr * a n`; the nesting was reproduced exactly.
-/

-- Reduction oeis-a367711.R1.H2.R2.H1.R1.H2.R1 of step oeis-a367711.R1.H2.R2.H1.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a367711_R1_H2_R2_H1_R1_H2_R1

open OMA.S_oeis_a367711

/-- The boundary index `n = 8`. -/
def H1 : Prop :=
  ∀ n : ℕ, 8 ≤ n → n = 8 → sopfr (a n) < n

/-- The remaining tail `n ≠ 8`. -/
def H2 : Prop :=
  ∀ n : ℕ, 8 ≤ n → n ≠ 8 → sopfr (a n) < n

theorem main : H1 → H2 → OMA.R_oeis_a367711_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 n h8
  by_cases h : n = 8
  · exact h1 n h8 h
  · exact h2 n h8 h

end OMA.R_oeis_a367711_R1_H2_R2_H1_R1_H2_R1
