import Mathlib

/-!
# A054393: permutations with certain forbidden subsequences

Source: https://oeis.org/A054393
Credit: @gaudinfrederic

Definition (OEIS): the number of permutations with certain forbidden
subsequences (Barcucci et al., "From Motzkin to Catalan Permutations",
Discrete Math. 217 (2000)); the entry interpolates between the Motzkin
and the Catalan numbers.

Conjecture (verbatim in the entry, R. J. Mathar 2015):
`(-n+3)*a(n) + (10*n-33)*a(n-1) + 5*(-7*n+24)*a(n-2)
+ 2*(22*n-63)*a(n-3) + 2*(5*n-78)*a(n-4) + (-55*n+357)*a(n-5)
+ (22*n-135)*a(n-6) + 3*(-n+6)*a(n-7) = 0`.

## Encoding

* The combinatorial definition is encoded through the entry's
  Mathematica implementation: `a(n)` is the `(1,1)`-entry of the
  `n`-th power of the `n × n` `0-1` matrix `M` with
  `M_{i,j} = 1` iff `j < i`, or `i = j ≤ 5`, or `j = i + 1`
  (`MatrixPower[M, n][[1,1]]` in the source), and `a(0) = 1`.
  In the `0`-indexed `Fin n` coordinates below, the diagonal condition
  `i = j ≤ 5` becomes `i = j ∧ i.val < 5`.
* `main` is the verbatim conjectured `P`-recurrence, stated for
  `n ≥ 7` so that all eight terms are defined.
-/

namespace OMA.S_oeis_a054393

/-- The `n × n` transition matrix of the Mathematica definition:
`M_{i,j} = 1` iff `j < i`, or `i = j` with `i < 5` (0-indexed), or
`j = i + 1`. -/
def mat (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if j < i ∨ (i = j ∧ i.val < 5) ∨ j.val = i.val + 1
    then 1 else 0

/-- `a(n)`: the `(0,0)`-entry of `mat n ^ n` for `n ≥ 1`, with
`a 0 = 1`. -/
def a (n : ℕ) : ℤ :=
  if h : n = 0 then 1
  else (mat n ^ n) ⟨0, Nat.pos_of_ne_zero h⟩ ⟨0, Nat.pos_of_ne_zero h⟩

/-- Mathar's conjectured recurrence in A054393, verbatim for
`n ≥ 7`. -/
theorem main :
    ∀ n : ℕ, 7 ≤ n →
      (-(n : ℤ) + 3) * a n + (10 * (n : ℤ) - 33) * a (n - 1) +
        5 * (-7 * (n : ℤ) + 24) * a (n - 2) +
        2 * (22 * (n : ℤ) - 63) * a (n - 3) +
        2 * (5 * (n : ℤ) - 78) * a (n - 4) +
        (-55 * (n : ℤ) + 357) * a (n - 5) +
        (22 * (n : ℤ) - 135) * a (n - 6) +
        3 * (-(n : ℤ) + 6) * a (n - 7) = 0 := by
  sorry

end OMA.S_oeis_a054393
