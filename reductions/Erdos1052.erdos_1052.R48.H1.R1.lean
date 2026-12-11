import OMAReductions.R_Erdos1052_erdos_1052_R48
import Mathlib

/-!
# Step `Erdos1052.R48.H1.R1`: split off `k = 0`, the base of the double exponential

`H1` of that reduction bounds a unitary perfect number by a double exponential in the count of its odd prime factors:

    ∀ k n, IsUnitaryPerfect n → (n.primeFactors.erase 2).card ≤ k → n < 2 ^ (2 ^ (k + 1))

The split is by `k = 0` versus `k > 0`:

* `H1` — `k = 0`: the hypothesis forces `(n.primeFactors.erase 2).card ≤ 0`, i.e. **`n` has no odd prime factors at
  all**, so `n` is a power of `2`. The bound reads `n < 2 ^ (2 ^ 1) = 4`, and the claim is that a unitary perfect number
  with no odd factor is at most `3` — a concrete finite check rather than an argument about towers.
* `H2` — `k > 0`: odd prime factors are permitted, and the bound is the genuine double exponential
  `2 ^ (2 ^ (k+1))`. This is the branch where the growth rate matters.

`k = 0` is the base of the tower `2 ↦ 2 ^ (2 ^ (k+1))`, and the tower's structure changes there: for `k = 0` the
exponent `2 ^ (k+1)` is `2` and the bound is a small constant, while for `k ≥ 1` the exponent is at least `4` and the
bound is already large. Both branches are nonempty (`k = 0` and `k = 1`), so there is no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_Erdos1052_erdos_1052_R48` (round 619); its
`open Finset` is repeated below (round 621); both branches inhabited (round 506/620); the axis is decidable and involves
no existential witness (round 509); no existential constant to combine (round 582/594).

Shallow node (`R48`) chosen from the 19 unused Erdos1052 candidates found this round, for a minimal import chain and
therefore a small build.
-/

-- Reduction Erdos1052.erdos_1052.R48.H1.R1 of step Erdos1052.erdos_1052.R48.H1
-- Credit: @thread3d

namespace OMA.R_Erdos1052_erdos_1052_R48_H1_R1

open Finset

/-- The base case `k = 0`, where `n` has no odd prime factor. -/
def H1 : Prop :=
  ∀ k n : ℕ, Erdos1052.IsUnitaryPerfect n → (n.primeFactors.erase 2).card ≤ k → k = 0 →
    n < 2 ^ (2 ^ (k + 1))

/-- The general case `k > 0`. -/
def H2 : Prop :=
  ∀ k n : ℕ, Erdos1052.IsUnitaryPerfect n → (n.primeFactors.erase 2).card ≤ k → k ≠ 0 →
    n < 2 ^ (2 ^ (k + 1))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R48.H1 := by
  intro h1 h2 k n hup hcard
  by_cases h : k = 0
  · exact h1 k n hup hcard h
  · exact h2 k n hup hcard h

end OMA.R_Erdos1052_erdos_1052_R48_H1_R1
