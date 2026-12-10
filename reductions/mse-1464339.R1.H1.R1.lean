import OMAReductions.R_mse_1464339_R1
import Mathlib

/-!
# Step `mse-1464339.R1.H1.R1`: split off the boundary prime `p = 3`

`H1` of that reduction asserts that for every prime `p` with `2 < p ≤ 15000` there is a prime `q` making
`(p-1)·q - 1` prime:

    ∀ p, p.Prime → 2 < p → p ≤ 15000 → ∃ q, q.Prime ∧ ((p-1) * q - 1).Prime

The hypothesis `2 < p` excludes only the prime `2` (and `1`, which is not prime), so `p = 3` is the smallest
admissible value. The split is by `p = 3` versus `3 < p`:

* `H1` — `p = 3`: the expression becomes `2q - 1`, so one must exhibit a prime `q` with `2q - 1` prime (for instance
  `q = 2` gives `3`, or `q = 3` gives `5`). A single concrete witness; no uniformity in `p` needed.
* `H2` — `3 < p ≤ 15000`: the general case over the bounded range, where the coefficient `p - 1` is at least `4` and
  the existence claim is the substantive one — a Dirichlet-type statement at each fixed `p`, restricted to a finite
  range so that individual witnesses suffice.

Both branches are nonempty (`p = 3` and `p = 5` both satisfy `2 < p ≤ 15000`), so there is no empty branch. The witness
`q` is bound inside each branch's conclusion, so `main` has no witness to choose between.

**Rules checked before writing:** parent declares `namespace OMA.R_mse_1464339_R1` (round 619) and has **no `open`
line** to repeat (round 621 — checked, not assumed); both branches inhabited (round 506/620).
-/

-- Reduction mse-1464339.R1.H1.R1 of step mse-1464339.R1.H1
-- Credit: @thread3d

namespace OMA.R_mse_1464339_R1_H1_R1

/-- The boundary prime `p = 3`, where the expression is `2q - 1`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 2 < p → p ≤ 15000 → p = 3 →
    ∃ q : ℕ, q.Prime ∧ ((p - 1) * q - 1).Prime

/-- The general primes `3 < p ≤ 15000`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 2 < p → p ≤ 15000 → p ≠ 3 →
    ∃ q : ℕ, q.Prime ∧ ((p - 1) * q - 1).Prime

theorem main : H1 → H2 → OMA.R_mse_1464339_R1.H1 := by
  intro h1 h2 p hp h2p hle
  by_cases h : p = 3
  · exact h1 p hp h2p hle h
  · exact h2 p hp h2p hle h

end OMA.R_mse_1464339_R1_H1_R1
