import Mathlib

/-!
# A401524: Subword complexity (number of distinct blocks of length n) of A400826.

Source: https://oeis.org/A401524 (and https://oeis.org/A400826 for the underlying word)
Credit: @rich2600
Method: found and checked with Binary Equation Paths (BEP, https://github.com/bepCreator/ndd).
A400826 is a function of the first run of the BEP floor walk n ↦ ⌊n/2⌋ (the number of opening
steps of equal parity, i.e. the trailing binary run of n), which is how this statement was read
and how the formula was checked numerically before it was written down.

The entry gives the formula (FORMULA section, Miquel Cerda, Oct 2026):
a(1) = 3, a(2) = 7, a(3) = 11, and for n ≥ 4, writing n = 2^m + q with 0 ≤ q < 2^m,
* a(n) = 2^(m+2)              if q = 0,
* a(n) = 2^(m+2) + 5q + 1     if 1 ≤ q < 2^(m-1),
* a(n) = 5·2^m + 3q - 1       if 2^(m-1) ≤ q < 2^m.
The edit history says a proof is in the linked Zenodo preprint (doi 10.5281/zenodo.23722394); the
statement below is that formula, for every n ≥ 1, with no restriction.

Conventions.
* `g n` is A400826(n) for n ≥ 1 (offset 1), given by the closed formula of A400826 (the PARI program
  there), which the entry says defines it for every n ≥ 1 independently of the Collatz conjecture:
  `g 1 = 0`; for odd n > 1, `g n = 2` when the 2-adic valuation of n + 1 is odd (binary expansion of
  n ends with an odd number of 1s) and `1` otherwise; `g (2^v) = v mod 2`; for other even n,
  `g n = 1 - (v₂(n) mod 2)`. This gives 0,1,1,0,2,0,2,1,2,0,1,1,2,0,1,0,..., the data of A400826.
* A block of length n is the word `g (i+1), …, g (i+n)` for some i ≥ 0, recorded as `Fin n → ℕ`;
  `a n` counts the distinct blocks.
* For n ≥ 4 the decomposition n = 2^m + q with 0 ≤ q < 2^m has m ≥ 2, so the statement quantifies
  over m ≥ 2 and q < 2^m.
-/

namespace OMA.S_oeis_a401524

/-- A400826(n) for n ≥ 1, by its closed formula. -/
def g (n : ℕ) : ℕ :=
  if n = 1 then 0
  else if n % 2 = 1 then (if padicValNat 2 (n + 1) % 2 = 1 then 2 else 1)
  else if n = 2 ^ padicValNat 2 n then padicValNat 2 n % 2
  else 1 - padicValNat 2 n % 2

/-- A401524(n): the number of distinct blocks of length `n` of A400826. -/
noncomputable def a (n : ℕ) : ℕ :=
  (Set.range fun i : ℕ => fun j : Fin n => g (i + 1 + j.val)).ncard

theorem main :
    a 1 = 3 ∧ a 2 = 7 ∧ a 3 = 11 ∧
    ∀ m q : ℕ, 2 ≤ m → q < 2 ^ m →
      a (2 ^ m + q) =
        if q = 0 then 2 ^ (m + 2)
        else if q < 2 ^ (m - 1) then 2 ^ (m + 2) + 5 * q + 1
        else 5 * 2 ^ m + 3 * q - 1 := by
  sorry

end OMA.S_oeis_a401524
