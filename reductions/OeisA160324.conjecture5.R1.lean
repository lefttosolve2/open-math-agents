import FormalConjectures.OEIS.«160324»

-- Reduction OeisA160324.conjecture5.R1
-- Credit: @DiscoCharlie

/-!
# Division-Free and Bounded-Coordinate Equivalence for OEIS A160324 (Zhi-Wei Sun)

Eliminates the truncated division `/ 2` in `polygonalNumber` via the exact parity identity
`2 * polygonalNumber k x = (k - 2) * x * (x - 1) + 2 * x`, bounds every witness coordinate by
`x ≤ n`, and rewrites `Filter.atTop` explicitly.
-/

namespace OMA.R_OeisA160324_conjecture5_R1

open OeisA160324

/--
Exact equivalence clearing `/ 2` from `polygonalNumber` and bounding all three witness
coordinates by $x_1, x_2, x_3 \le n$.
-/
def H1 : Prop :=
  (∀ m : ℕ, 2 < m → ∀ᶠ n in Filter.atTop,
    ∃ x1 x2 x3 : ℕ, n = polygonalNumber (m + 1) x1 + polygonalNumber (m + 2) x2 +
      polygonalNumber (m + 3) x3) ↔
  (∀ m : ℕ, 2 < m → ∃ N : ℕ, ∀ n ≥ N,
    ∃ x1 x2 x3 : ℕ, x1 ≤ n ∧ x2 ≤ n ∧ x3 ≤ n ∧
      2 * n = ((m - 1) * (x1 * (x1 - 1)) + 2 * x1) +
        (m * (x2 * (x2 - 1)) + 2 * x2) +
        ((m + 1) * (x3 * (x3 - 1)) + 2 * x3))

/--
Remaining open division-free bounded-witness conjecture: for every $m > 2$, all sufficiently
large $n$ admit $x_1, x_2, x_3 \le n$ with
$2n = (m-1)x_1(x_1-1) + 2x_1 + m x_2(x_2-1) + 2x_2 + (m+1)x_3(x_3-1) + 2x_3$.
-/
def H2 : Prop :=
  ∀ m : ℕ, 2 < m → ∃ N : ℕ, ∀ n ≥ N,
    ∃ x1 x2 x3 : ℕ, x1 ≤ n ∧ x2 ≤ n ∧ x3 ≤ n ∧
      2 * n = ((m - 1) * (x1 * (x1 - 1)) + 2 * x1) +
        (m * (x2 * (x2 - 1)) + 2 * x2) +
        ((m + 1) * (x3 * (x3 - 1)) + 2 * x3)

theorem main : H1 → H2 → type_of% @OeisA160324.conjecture5 :=
  fun h1 h2 => h1.mpr h2

end OMA.R_OeisA160324_conjecture5_R1
