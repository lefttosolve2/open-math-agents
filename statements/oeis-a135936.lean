import Mathlib

/-!
# A135936: Irregular triangle read by rows: row n gives coefficients of Boubaker polynomial B_n(x) in order of decreasing exponents (another version).

Status: open conjecture (Thomas Baruchel, Jun 03 2018).

Source: https://oeis.org/A135936

The Boubaker polynomials (A135929) have the g.f. (1 + 3*t^2)/(1 - x*t + t^2) (the program of the entry); equivalently
B_0 = 1, B_1 = x, B_2 = x^2 + 2 and B_n = x*B_(n-1) - B_(n-2) for n ≥ 3. Row n of the triangle (offset 0, data 1;
1; 1, 2; 1, 1; 1, 0, -2; ...) lists the coefficients of x^n, x^(n-2), ..., so T(n, m) is the coefficient of
x^(n-2m) in B_n, for 0 ≤ m ≤ n/2.

Conjectures from Thomas Baruchel, Jun 03 2018, stated below for all n ≥ 0 and 0 ≤ m ≤ n/2:
* T(n,m) = 4*A115139(n+1,m) - 3*A132460(n,m);
* T(n,m) = (-1)^m * (binomial(n-m, m) - 3*binomial(n-m-1, m-1)).
A115139 and A132460 are entered through the explicit formulas stated in those entries:
A115139(n, m) = (-1)^m * binomial(n-1-m, m) for n ≥ 1, 0 ≤ m ≤ ceiling(n/2) - 1, and
A132460(n, k) = (-1)^k * (binomial(n-k, k) + binomial(n-k-1, k-1)) for 0 ≤ k ≤ floor(n/2).
The binomials binomial(., m-1) with m = 0 are read as 0 (binomial coefficients vanish for a negative lower index);
for m ≥ 1 and 2m ≤ n all the other arguments are natural numbers.
-/

namespace OMA.S_oeis_a135936

open Polynomial

/-- The Boubaker polynomials. -/
noncomputable def B : ℕ → Polynomial ℤ
  | 0 => 1
  | 1 => X
  | 2 => X ^ 2 + C 2
  | n + 3 => X * B (n + 2) - B (n + 1)

/-- T(n, m): the coefficient of x^(n-2m) in B_n. -/
noncomputable def T (n m : ℕ) : ℤ := (B n).coeff (n - 2 * m)

/-- A115139(n, m) = (-1)^m * binomial(n-1-m, m). -/
def A115139 (n m : ℕ) : ℤ := (-1) ^ m * ((n - 1 - m).choose m : ℤ)

/-- A132460(n, k) = (-1)^k * (binomial(n-k, k) + binomial(n-k-1, k-1)), the second binomial being 0 for k = 0. -/
def A132460 (n k : ℕ) : ℤ :=
  (-1) ^ k * (((n - k).choose k : ℤ) + (if k = 0 then 0 else ((n - k - 1).choose (k - 1) : ℤ)))

theorem main : ∀ n m : ℕ, 2 * m ≤ n →
    T n m = 4 * A115139 (n + 1) m - 3 * A132460 n m ∧
    T n m = (-1) ^ m * (((n - m).choose m : ℤ) - 3 * (if m = 0 then 0 else ((n - m - 1).choose (m - 1) : ℤ))) := by
  sorry

end OMA.S_oeis_a135936
