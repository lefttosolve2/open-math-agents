import Mathlib

/-!
# A007949: Greatest k such that 3^k divides n. Or, 3-adic valuation of n.

Source: https://oeis.org/A007949
Credit: @haibaoseal

The entry is the exponent of the largest power of `3` dividing `n`, i.e. the `3`-adic
valuation of `n` (data begin `0, 0, 0, 1, 0, 0, 1, 0, 2, 2, ...` at offset `0`).

Two conventions are pinned here:
* for `n >= 1` the set `{k : 3 ^ k ∣ n}` is finite and nonempty (`k = 0` always works), so
  the greatest such `k` is its supremum;
* for `n = 0` every `k` satisfies `3 ^ k ∣ 0`, the set is unbounded, and the supremum of an
  unbounded set of naturals is `0` in Mathlib, which matches the entry's convention
  `a(0) = 0` (and PARI's `valuation(0, 3) = 0`).

`main` states that this greatest-`k` description agrees with Mathlib's `padicValNat 3`,
the `3`-adic valuation of `n`.
-/

namespace OMA.S_oeis_a007949

/-- OEIS A007949: the greatest `k` with `3 ^ k ∣ n` (the `3`-adic valuation of `n`). -/
noncomputable def a (n : ℕ) : ℕ := sSup {k : ℕ | (3 : ℕ) ^ k ∣ n}

/-- The entry equals the `3`-adic valuation. -/
theorem main : ∀ n : ℕ, a n = padicValNat 3 n := by
  sorry

end OMA.S_oeis_a007949
