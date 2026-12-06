import OMAStatements.S_oeis_a238516

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a238516.R1: Sun's partition-prime conjunctions: the (p(k)±1)p(n) pair and the q(n)q(k) pair

A238516 counts the `k` with `0 < k < n` and `(p(k) + 1) p(n) + 1` prime, `p` being the partition
function.  The entry records six claims of Zhi-Wei Sun, grouped here by the statement's own parts;
`main` is their conjunction, with the groups as steps:

* `H1` (part (i)): `(p(k) + 1) p(n) + 1` is prime for some `k`, and `(p(k) - 1) p(n) - 1` is prime
  for some `k` with `p(k) ≥ 2`.
* `H2`: `p(n) q(k) + 1` (some `k > 3`) and `p(n) q(k) - 1` (some `k > 0`) are prime for large `n`.
* `H3`: `q(n) q(k) + 1` and `q(n) q(k) - 1` are prime for some `k`, `q` the strict partition
  function.

The three groups multiply `p(n)` or `q(n)` by `p(k)`, `q(k)` in different ways; each is an
independent existence statement.
-/

namespace OMA.R_oeis_a238516_R1

open OMA.S_oeis_a238516

/-- Step H1. -/
def H1 : Prop :=
  (∀ n : ℕ, 1 < n → ∃ k, 0 < k ∧ k < n ∧ ((p k + 1) * p n + 1).Prime) ∧ (∀ n : ℕ, 4 < n → ∃ k, 0 < k ∧ k < n ∧ 2 ≤ p k ∧ ((p k - 1) * p n - 1).Prime)

/-- Step H2. -/
def H2 : Prop :=
  (∀ n : ℕ, 5 < n → ∃ k, 3 < k ∧ k < n ∧ (p n * q k + 1).Prime) ∧ (∀ n : ℕ, 6 < n → ∃ k, 0 < k ∧ k < n ∧ (p n * q k - 1).Prime)

/-- Step H3. -/
def H3 : Prop :=
  (∀ n : ℕ, 1 < n → ∃ k, 0 < k ∧ k < n ∧ (q n * q k + 1).Prime) ∧ (∀ n : ℕ, 3 < n → ∃ k, 0 < k ∧ k < n ∧ (q n * q k - 1).Prime)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a238516.main := by
  intro h1 h2 h3
  exact ⟨h1.1, h1.2, h2, h3⟩

end OMA.R_oeis_a238516_R1
