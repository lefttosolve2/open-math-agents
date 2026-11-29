import Mathlib

/-!
# A094787: a(n) = smallest prime p such that p + n is a perfect power m^k, k ≥ 2

Source: https://oeis.org/A094787
Credit: @gaudinfrederic

Conjecture (in the entry): every prime is contained in this sequence.

## Encoding

* `a n` is the least prime `p` such that `p + n` is a perfect power
  `m ^ k` with `k ≥ 2` (no constraint on `m`, as the source states it; the
  degenerate `m ≤ 1` cases cannot occur anyway since `p + n ≥ 3`). When no
  such prime exists the `sInf` of the empty set gives `0`, which is never
  prime, so the range claim `a n = q` with `q` prime is unaffected.
* Offset `1`: `a n` is quantified for `n ≥ 1` (the OEIS data starts
  `a 1 = 3`, `a 2 = 2`, `a 3 = 5`, ...).
-/

namespace OMA.S_oeis_a094787

/-- `a n`: the smallest prime `p` with `p + n` a perfect power, `0` if none. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ ∃ m k : ℕ, 2 ≤ k ∧ p + n = m ^ k}

/-- The conjecture on A094787: every prime `q` is a term, `q = a n` for some
`n ≥ 1`. -/
theorem main : ∀ q : ℕ, q.Prime → ∃ n : ℕ, 1 ≤ n ∧ a n = q := by
  sorry

end OMA.S_oeis_a094787
