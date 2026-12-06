import OMAStatements.S_oeis_a254629

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a254629.R1: positivity, the a(n) > 1 tail, and the six polynomial forms of A254629

A254629 counts the triples `(x, y, z)` with `n = x^2 + y(y+1) + z(4z+1)`.  The entry states one
conjecture in three parts, and `main` is their conjunction:

* `H1`: the count is positive for every `n`.
* `H2`: the count is greater than `1` for every `n > 338`.
* `H3`: each of the six polynomials `3x^2+x`, `(7x^2+3x)/2`, `(9x^2-x)/2`, `(11x^2-7x)/2`,
  `(15x^2-7x)/2`, `(15x^2-11x)/2` represents every `n` in the form `x^2 + y(y+1) + f(z)`.

`H1` and `H2` are lower bounds on the counting function; `H3` is a family of representation claims
for six other polynomials.
-/

namespace OMA.R_oeis_a254629_R1

open OMA.S_oeis_a254629

/-- Step H1. -/
def H1 : Prop :=
  (∀ n : ℕ, 0 < a n)

/-- Step H2. -/
def H2 : Prop :=
  (∀ n : ℕ, 338 < n → 1 < a n)

/-- Step H3. -/
def H3 : Prop :=
  ∀ f ∈ polys, ∀ n : ℕ, ∃ x y z : ℕ, n = x ^ 2 + y * (y + 1) + f z

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a254629.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a254629_R1
