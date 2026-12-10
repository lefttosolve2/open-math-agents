import OMAStatements.S_oeis_a349530

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a349530.R1: Sun's three conjectures on k(k^4+1) modulo m^2

A349530 is the least `m` making `k(k^4+1)`, `k = 1..n`, pairwise distinct modulo `m^2`.  Zhi-Wei
Sun states three conjectures, the three conjuncts of `main`:

* `H1`: between consecutive powers of 25, `a(n)` is `3 * 5^e` up to `3 * 25^e` and `5^(e+1)`
  beyond.
* `H2`: the analogous least `m` for `18 k (k^4+1)` is the least power of 5 at least `sqrt(n)`,
  except that it is `19` for `25 < n <= 45`.
* `H3`: the least `m` for distinctness modulo `m` (not `m^2`) is `3 * 5^e` up to `3 * 5^e` and
  `5^(e+1)` beyond, unless `n` is one of the eight listed values.

The three parts concern three different moduli; nothing is weakened.
-/

namespace OMA.R_oeis_a349530_R1

open OMA.S_oeis_a349530

/-- Step H1: the value of a(n) between consecutive powers of 25 -/
def H1 : Prop :=
  (∀ n e : ℕ, 25 ^ e < n → n ≤ 25 ^ (e + 1) → a n = if n ≤ 3 * 25 ^ e then 3 * 5 ^ e else 5 ^ (e + 1))

/-- Step H2: the variant for 18 k (k^4+1) with its single exception -/
def H2 : Prop :=
  (∀ n : ℕ, 1 ≤ n → f n = if 25 < n ∧ n ≤ 45 then 19 else pow5ge n)

/-- Step H3: the mod-m variant with its eight exceptions -/
def H3 : Prop :=
  (∀ n e : ℕ, 1 ≤ n → n ∉ ({26, 27, 28, 626, 627, 628, 629, 630} : Finset ℕ) → (5 ^ e < n → n ≤ 3 * 5 ^ e → D n = 3 * 5 ^ e) ∧ (3 * 5 ^ e < n → n ≤ 5 ^ (e + 1) → D n = 5 ^ (e + 1)))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a349530.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a349530_R1
