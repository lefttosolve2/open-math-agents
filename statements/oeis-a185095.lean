import Mathlib

/-!
# OEIS A185095: Row generating functions, trig power sums, column rational g.f., and path walks

Source: https://oeis.org/A185095

OEIS A185095 is a rectangular array `(R_q(n))_{q ≥ 1, n ≥ 0}` whose `q`-th row has generating
function
`F_q(x) = (∑_{r=0}^{q-1} (q - r) * (-1)^r * binomial(2*q - r, r) * x^r) / (∑_{s=0}^q (-1)^s * binomial(2*q - s, s) * x^s)`.

The entry states three conjectures (proved in Barbero 2014, modulo a typographical upper bound
`n + 1` in place of `q` in the first formula):
1. Literally summing `j = 1, ..., n + 1` in `2^(2n) * ∑ cos(j*π/(2q+1))^(2n)` fails (e.g. at
   `q = 1, n = 1`), whereas summing `j = 1, ..., q` holds for all `q ≥ 1, n ≥ 0`.
2. For every `n ≥ 0`, the column generating function `G_n(x) = ∑_{q ≥ 0} R_{q+1}(n) * x^q` has
   the form `H_n(x) / (1 - x)^2` for a polynomial `H_n(x) ∈ ℤ[x]`.
3. For every `q ≥ 1, n ≥ 0`, `2 * R_q(n)` equals `A198632(2*q, n)`, the number of closed walks of
   length `2*n` on the path graph `P_{2q}` with `2q` vertices.
-/

namespace OMA.S_oeis_a185095

/-- Numerator polynomial of row `q` generating function in OEIS A185095. -/
noncomputable def rowNumPoly (q : ℕ) : Polynomial ℤ :=
  ∑ r ∈ Finset.range q,
    Polynomial.C (((q - r : ℕ) : ℤ) * (-1 : ℤ) ^ r * (Nat.choose (2 * q - r) r : ℤ)) *
      Polynomial.X ^ r

/-- Denominator polynomial of row `q` generating function in OEIS A185095. -/
noncomputable def rowDenPoly (q : ℕ) : Polynomial ℤ :=
  ∑ s ∈ Finset.range (q + 1),
    Polynomial.C ((-1 : ℤ) ^ s * (Nat.choose (2 * q - s) s : ℤ)) * Polynomial.X ^ s

/-- Formal power series inverse of `rowDenPoly q` in `PowerSeries ℤ` (valid for `q ≥ 1` since
constant coefficient is `1`). -/
noncomputable def rowDenInv (q : ℕ) : PowerSeries ℤ :=
  PowerSeries.invOfUnit (rowDenPoly q : PowerSeries ℤ) 1

/-- The `(q, n)` entry `A185095(q, n)` for `q ≥ 1, n ≥ 0`, defined as the coefficient of `x^n`
in `rowNumPoly q / rowDenPoly q`. -/
noncomputable def rowEntry (q n : ℕ) : ℤ :=
  PowerSeries.coeff n ((rowNumPoly q : PowerSeries ℤ) * rowDenInv q)

/-- Column `n` generating function `G_n(x) = ∑_{q ≥ 0} R_{q+1}(n) x^q` as a formal power series. -/
noncomputable def colGF (n : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun q => rowEntry (q + 1) n

/-- Number of closed walks of length `2*n` on the path graph `P_m` with `m` vertices (`Fin m`)
where `i` and `j` are adjacent iff `|i - j| = 1`. -/
noncomputable def closedEvenWalksPath (m n : ℕ) : ℕ := by
  classical
  exact Fintype.card { w : Fin (2 * n + 1) → Fin m //
    w 0 = w ⟨2 * n, Nat.lt_succ_self _⟩ ∧
    ∀ t : Fin (2 * n), Int.natAbs ((w t.castSucc : ℤ) - (w t.succ : ℤ)) = 1 }

/-- Verification of the conjectures stated in OEIS A185095:
(1a) the literal `j = 1 .. n+1` trig formula is false as written;
(1b) with the intended summation limit `j = 1 .. q`, `R_q(n) = 2^(2n) ∑_{j=1}^q cos(jπ/(2q+1))^(2n)`;
(2) every column generating function `G_n(x)` satisfies `(1 - x)^2 * G_n(x) = H_n(x)` for a polynomial `H_n ∈ ℤ[x]`;
(3) `2 * A185095(q, n) = A198632(2q, n)` (closed walks of length `2n` on `P_{2q}`) for all `q ≥ 1, n ≥ 0`. -/
theorem main :
    (¬ ∀ q ≥ 1, ∀ n : ℕ,
      (rowEntry q n : ℝ) =
        (2 : ℝ) ^ (2 * n) * ∑ j ∈ Finset.Icc 1 (n + 1),
          (Real.cos ((j : ℝ) * Real.pi / (2 * (q : ℝ) + 1))) ^ (2 * n)) ∧
    (∀ q ≥ 1, ∀ n : ℕ,
      (rowEntry q n : ℝ) =
        (2 : ℝ) ^ (2 * n) * ∑ j ∈ Finset.Icc 1 q,
          (Real.cos ((j : ℝ) * Real.pi / (2 * (q : ℝ) + 1))) ^ (2 * n)) ∧
    (∀ n : ℕ, ∃ H : Polynomial ℤ,
      ((1 - PowerSeries.X : PowerSeries ℤ) ^ 2) * colGF n = (H : PowerSeries ℤ)) ∧
    (∀ q ≥ 1, ∀ n : ℕ,
      2 * rowEntry q n = (closedEvenWalksPath (2 * q) n : ℤ)) := by
  sorry

end OMA.S_oeis_a185095
