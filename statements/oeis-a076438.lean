import Mathlib

/-!
# A076438: numbers with an apparently unique representation as a
difference of two perfect powers

Source: https://oeis.org/A076438
Credit: @gaudinfrederic

Definition (OEIS): "Numbers k which appear to have a unique
representation as the difference of two perfect powers; that is, there
is only one solution to Pillai's equation a^x - b^y = k, with a > 0,
b > 0, x > 1, y > 1."

The entry notes this is the classic Diophantine equation of
S. S. Pillai, who conjectured only finitely many solutions for each
`k`, generalizing Catalan's conjecture.

`main` states the conjectural content of the entry: each of the 54
listed terms admits exactly one solution `(a, x, b, y)` to
`a^x = b^y + k` with `a, b > 0` and `x, y > 1`.

## Encoding

* `a^x - b^y = k` with `k > 0` is written `a ^ x = b ^ y + k` over
  `ℕ`; uniqueness is `∃!` over the quadruple `(a, x, b, y)`.
-/

namespace OMA.S_oeis_a076438

/-- The conjectural content of A076438: each listed `k` has exactly
one solution `(a, x, b, y)` to Pillai's equation
`a ^ x = b ^ y + k` with `a, b > 0` and `x, y > 1`. -/
theorem main :
    ∀ k ∈ ({1, 2, 10, 29, 30, 38, 43, 46, 52, 59, 122, 126, 138, 142,
      146, 150, 154, 166, 170, 173, 181, 190, 194, 214, 222, 234, 263,
      270, 282, 283, 298, 317, 318, 332, 338, 342, 347, 349, 354, 361,
      370, 379, 382, 383, 386, 406, 419, 428, 436, 461, 467, 479, 484,
      486} : Finset ℕ),
    ∃! t : ℕ × ℕ × ℕ × ℕ,
      0 < t.1 ∧ 0 < t.2.1 ∧ 1 < t.2.2.1 ∧ 1 < t.2.2.2 ∧
        t.1 ^ t.2.2.1 = t.2.1 ^ t.2.2.2 + k := by
  sorry

end OMA.S_oeis_a076438
