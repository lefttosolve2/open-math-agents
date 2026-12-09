import OMAReductions.R_oeis_a093811_R1_H3_R1
import Mathlib

/-!
# A093811, step `oeis-a093811.R1.H3.R1.H2`: the `10^9` split

`H2` of that reduction bounds the digit-product sum below the top decade:
`∀ K n, 18 ≤ K → n < 10^(K-1) → 3 * digitProductSum n < 4 * 9^K`.

The split is at `n = 10^9`, the threshold that this problem already uses for divisors (see the sibling
steps `H3` and `H4` of the same reduction).  It is a genuine distinction, not a convenience:

* `H1` — `n < 10^9`: only the small divisors contribute, and `digitProductSum` can be bounded crudely against
  `9^K`, because `n`'s decimal length is bounded independently of `K`.
* `H2` — `10^9 ≤ n`: the large divisors matter, and the bound has to go through the decade structure that
  `H3`/`H4` also use.

Since `n < 10^(K-1)` is assumed in both, `K` is automatically at least `10` in the second case, so the two
cases are disjoint in substance as well as in hypothesis.
-/

-- Reduction oeis-a093811.R1.H3.R1.H2.R1 of step oeis-a093811.R1.H3.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a093811_R1_H3_R1_H2_R1

open OMA.S_oeis_a093811

/-- The small range `n < 10^9`. -/
def H1 : Prop :=
  ∀ K n : ℕ, 18 ≤ K → n < 10 ^ (K - 1) → n < 10 ^ 9 → 3 * digitProductSum n < 4 * 9 ^ K

/-- The large range `10^9 ≤ n`. -/
def H2 : Prop :=
  ∀ K n : ℕ, 18 ≤ K → n < 10 ^ (K - 1) → 10 ^ 9 ≤ n → 3 * digitProductSum n < 4 * 9 ^ K

theorem main : H1 → H2 → OMA.R_oeis_a093811_R1_H3_R1.H2 := by
  intro h1 h2 K n hK hn
  by_cases hsmall : n < 10 ^ 9
  · exact h1 K n hK hn hsmall
  · exact h2 K n hK hn (by omega)

end OMA.R_oeis_a093811_R1_H3_R1_H2_R1
