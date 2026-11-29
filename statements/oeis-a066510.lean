import Mathlib

/-!
# A066510: conjectured list of numbers not of the form `r^i - s^j`
over the integers

Source: https://oeis.org/A066510
Credit: @gaudinfrederic

Definition (OEIS): "Conjectured list of positive numbers which are
not of the form r^i-s^j, where r,s,i,j are integers with i>1, j>1."

Comments (verbatim in the entry): "This is a famous hard problem and
the terms shown are only conjectured values"; the terms shown are not
the difference of two powers below 10^27 (M. Fiorentini).

`main` states the conjectured completeness of the list: the positive
integers `n` with no integer solution to `r^i = s^j + n` are exactly
the 51 listed terms.

## Encoding

* Unlike A074981 the bases `r, s` range over `ℤ` (the source omits
  positivity), so `r ^ i = s ^ j + n` is stated over `ℤ` with
  `i, j > 1` natural exponents. `n = 0` is excluded since
  `2 ^ 2 = 2 ^ 2 + 0`.
-/

namespace OMA.S_oeis_a066510

/-- The conjectured completeness of A066510: `n` is not a difference
of two integer powers with exponents `> 1` iff `n` is one of the 51
listed terms. -/
theorem main :
    {n : ℕ | ∀ r s : ℤ, ∀ i j : ℕ, 1 < i → 1 < j →
      r ^ i ≠ s ^ j + (n : ℤ)} =
      {6, 14, 34, 42, 58, 62, 66, 70, 78, 86, 90, 102, 110, 114, 130,
       158, 178, 182, 202, 210, 230, 238, 254, 258, 266, 274, 278, 302,
       306, 310, 314, 322, 326, 330, 358, 374, 378, 390, 394, 398, 402,
       410, 418, 422, 426, 430, 434, 438, 446, 450, 454} := by
  sorry

end OMA.S_oeis_a066510
