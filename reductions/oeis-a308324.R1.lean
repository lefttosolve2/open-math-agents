import OMAStatements.S_oeis_a308324
import Mathlib

/-!
# Reduction oeis-a308324.R1 of A308324

Credit: @SebasBlackburn

The conjecture of Bennett recorded in OEIS A308324: the only value of `m ^ k - m`
(with `m` an odd prime, `k > 0`) admitting two distinct representations is `0`
(the degenerate `k = 1` case) and `2184 = 3 ^ 7 - 3 = 13 ^ 3 - 13`.

The empirical witness `m = 13, k = 3` and `m = 3, k = 7` produces exactly the
exceptional value `2184`, so it is not a counterexample to the statement: the
statement already allows that value.

This file splits the target into

* `H1`: the degenerate exponent case, where one of the two exponents equals `1`;
  then the corresponding value `m ^ 1 - m` is `0`, which the statement allows.
  It is discharged in the step file `oeis-a308324.R1.H1`.

* `H2`: the remaining case, where both exponents are at least `2` (this includes
  the deep part: two genuinely different primorial power differences).

`main` proves the target from `H1` and `H2`; no `sorry` occurs.
-/

namespace OMA.R_oeis_a308324_R1

open OMA.S_oeis_a308324

/-- The degenerate exponent case: if one exponent is `1`, the difference `m ^ k - m`
vanishes, so the conclusion of the target holds. -/
def H1 : Prop :=
  ∀ m k m' k' : ℕ, m.Prime → Odd m → 0 < k → m'.Prime → Odd m' → 0 < k' →
    (m, k) ≠ (m', k') → m ^ k - m = m' ^ k' - m' → (k = 1 ∨ k' = 1) →
    (m ^ k - m = 0 ∨ m ^ k - m = 2184)

/-- The open core: both exponents are at least `2` (so no difference is the
degenerate `0` coming from `k = 1`). -/
def H2 : Prop :=
  ∀ m k m' k' : ℕ, m.Prime → Odd m → 0 < k → m'.Prime → Odd m' → 0 < k' →
    (m, k) ≠ (m', k') → m ^ k - m = m' ^ k' - m' → 2 ≤ k → 2 ≤ k' →
    (m ^ k - m = 0 ∨ m ^ k - m = 2184)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a308324.main := by
  intro h1 h2 m k m' k' hm hmo hk hm' hm'o hk' hne heq
  by_cases hdeg : k = 1 ∨ k' = 1
  · exact h1 m k m' k' hm hmo hk hm' hm'o hk' hne heq hdeg
  · rw [not_or] at hdeg
    exact h2 m k m' k' hm hmo hk hm' hm'o hk' hne heq (by omega) (by omega)

end OMA.R_oeis_a308324_R1
