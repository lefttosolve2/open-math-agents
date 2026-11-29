import Mathlib

/-!
# A391906: growth rate of numerators of convergents built from A390946

Source: https://oeis.org/A391906
Credit: @lightsmite

A391906(n) is the numerator of the n-th convergent of the continued fraction [0; c(1), c(2), ...],
where c(1), c(2), ... are the terms of A390946: the continued fraction expansions (after the leading
0) of the fractions prime(i)/prime(j), read row by row for j = 2, 3, ... and, within a row,
i = 1, ..., j - 1 (so 2/3, 2/5, 3/5, 2/7, 3/7, 5/7, ...).

Conjecture (OEIS, corrected by Jwalin Bhatt, Jun 18 2026): lim_{n->oo} a(n)^(1/n) = Lévy's constant
(A086702).

Formalization notes:
- The %N line of A390946 says "prime(i)/prime(j+1) for j >= 1, 1 <= i < j", which would omit 2/3 and
  every fraction prime(j)/prime(j+1). Its data, %e example (2/3 -> 1, 2; 2/5 -> 2, 2; 3/5 -> 1, 1, 2;
  2/7 -> 3, 2; ...) and PARI/Python programs use all numerators prime(i) < prime(j); we follow the
  data. With `Nat.nth Nat.Prime` (0-indexed: `Nat.nth Nat.Prime 0 = 2`), row `d ≥ 1` is the
  expansions of `p_i / p_d` for `i = 0, ..., d - 1`.
- `cfList a b` is the Euclidean expansion of b/a, i.e. the partial quotients of a/b after the leading
  0 when a < b; it ends in a quotient ≥ 2, as PARI's `contfrac` and sympy's iterator do.
- Offset 1: a(n) = h_n with h_0 = 0, h_{-1} = 1, h_n = c(n) h_{n-1} + h_{n-2}, so a(1) = 1,
  a(2) = 2, a(3) = 5. The definitions reproduce all 31 listed terms (1, 2, 5, 12, 17, 29, 75, 254,
  ..., 610241072937), checked numerically.
- Lévy's constant is written explicitly as exp(π² / (12 log 2)); Mathlib has no definition of it.
  The real power is `rpow` with exponent 1/n (at n = 0 the value is irrelevant to the limit).
-/

namespace OMA.S_oeis_a391906

/-- Continued fraction partial quotients of b/a by the Euclidean algorithm (for a < b these are the
quotients of a/b after the leading 0). -/
def cfList (a b : ℕ) : List ℕ :=
  if h : a = 0 then [] else (b / a) :: cfList (b % a) a
termination_by a
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)

/-- The `d`-th prime, 0-indexed (`p 0 = 2`). -/
noncomputable def p (d : ℕ) : ℕ := Nat.nth Nat.Prime d

/-- A prefix of A390946 containing at least `N + 1` terms: the rows for the denominators
`p 1, ..., p (N + 1)`, each row `d` listing the expansions of `p i / p d` for `i < d`. -/
noncomputable def prefixList (N : ℕ) : List ℕ :=
  (List.range (N + 2)).flatMap (fun d =>
    (List.range d).flatMap (fun i => cfList (p i) (p d)))

/-- The n-th term of A390946 (offset 1). -/
noncomputable def c (n : ℕ) : ℕ := (prefixList n).getD (n - 1) 0

/-- Pair (h_n, h_{n-1}) of numerators of convergents of [0; c 1, c 2, ...]. -/
noncomputable def hp : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | n + 1 => (c (n + 1) * (hp n).1 + (hp n).2, (hp n).1)

/-- A391906: numerators of the convergents, offset 1. -/
noncomputable def a (n : ℕ) : ℕ := (hp n).1

/-- Lévy's constant exp(π² / (12 log 2)). -/
noncomputable def levy : ℝ := Real.exp (Real.pi ^ 2 / (12 * Real.log 2))

theorem main :
    Filter.Tendsto (fun n : ℕ => ((a n : ℝ)) ^ (1 / (n : ℝ))) Filter.atTop (nhds levy) := by
  sorry

end OMA.S_oeis_a391906
