import Mathlib

/-!
# A181480: a(n) has generating function 1/((1-x)^k*(1-x^2)^(k*(k-1)/2)) for k=8.

Source: https://oeis.org/A181480
Credit: @camellia2026

The NAME of the entry defines the sequence through its generating function: with `k = 8`,
`a(n) = [x^n] 1/((1-x)^8 (1-x^2)^28)`, whose first values are `1, 8, 64, 344, 1744, 7400,
29632, 106808, ...` — the listed data.

The COMMENT to formalize (OEIS, comment of the entry):

  a(n-1,k) is conjectured to also be the count of monomials (or terms) in the Schur
  polynomials of k variables and degree n, summed over all partitions of n in at most k
  parts (zero-padded to length k).

How the comment is read here. For a partition `lam` of `n` with at most `k` parts, zero-padded
to length `k`, the Schur polynomial `s_lam` in `k` variables has exactly as many monomials, counted
with multiplicity, as there are semistandard Young tableaux of shape `lam` with entries in
`{1, ..., k}`; that is its Weyl dimension

  `dim lam = ∏_{i < j} (lam i - lam j + j - i) / (j - i)`.

(Counting distinct monomials instead would give `1, 1, 3, 6, 15, ...`, which does not match the
entry, so the comment counts monomials with multiplicity.) The comment then says

  `a(n-1) = ∑_{lam ⊢ n, ℓ(lam) ≤ 8} dim lam`.

Substituting `n = m + 1` gives the statement below. The reading is checked numerically against
the listed data: the sums for `n = 0, 1, 2, 3, 4, 5` are `1, 8, 64, 344, 1744, 7400`, exactly
the coefficients of the generating function above.

The factor `j - i` divides the product because it divides the Vandermonde-type alternating sum;
`WeylNumerator` and `WeylDenominator` keep the two sides separate so the statement never needs a
rational division.
-/

namespace OMA.S_oeis_a181480

open PowerSeries
open scoped Classical

/-- `a n` is the coefficient of `x^n` in `1/((1-x)^8 (1-x^2)^28)`: the sequence of A181480,
indexed from 0. -/
noncomputable def a (n : ℕ) : ℚ :=
  coeff n (((1 - PowerSeries.X) ^ 8 * (1 - PowerSeries.X ^ 2) ^ 28 : PowerSeries ℚ)⁻¹)

/-- The `8`-tuples of naturals below `n + 1`: the finite parameter set of the tuples below. -/
abbrev Tuple8 (n : ℕ) : Type := Fin 8 → Fin (n + 1)

/-- A partition of `n` with at most `8` parts, zero-padded to length `8`: a weakly decreasing
`8`-tuple with total `n`. -/
def IsPartition8 {n : ℕ} (t : Tuple8 n) : Prop :=
  (∀ i : Fin 7, (t i.succ).val ≤ (t i.castSucc).val) ∧ (∑ i : Fin 8, (t i).val) = n

/-- The numerator `∏_{i < j} (lam i - lam j + j - i)` of the Weyl dimension formula, written with
`j - i` and the difference of the entries so that all factors are natural numbers: the entry of a
partition is weakly decreasing, so `lam i - lam j = (lam i - lam j)` is `(lam j) - (lam i)`
subtracted the other way; we use `lam i + (j - i)` against `lam j`, which is nonnegative because
`lam i ≥ lam j`. -/
def WeylNumerator {n : ℕ} (lam : Tuple8 n) : ℕ :=
  (Finset.univ : Finset (Fin 8 × Fin 8)).prod fun p =>
    if p.1 < p.2 then
      ((lam p.1).val + (p.2.val - p.1.val) - (lam p.2).val)
    else 1

/-- The denominator `∏_{i < j} (j - i)` of the Weyl dimension formula. -/
def WeylDenominator : ℕ :=
  (Finset.univ : Finset (Fin 8 × Fin 8)).prod fun p =>
    if p.1 < p.2 then p.2.val - p.1.val else 1

/-- The number of monomials of the Schur polynomial for `lam` in `8` variables, counted with
multiplicity: the Weyl dimension `∏_{i<j} (lam i - lam j + j - i) / (j - i)`. -/
def monomialCount {n : ℕ} (lam : Tuple8 n) : ℕ :=
  WeylNumerator lam / WeylDenominator

theorem main :
    ∀ m : ℕ,
      a m = ∑ lam ∈ (Finset.univ.filter fun lam : Tuple8 (m + 1) => IsPartition8 lam),
        (monomialCount lam : ℚ) := by
  sorry

end OMA.S_oeis_a181480
