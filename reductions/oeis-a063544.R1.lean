import OMAStatements.S_oeis_a063544

-- Reduction oeis-a063544.R1 of A063544: Smallest number of triangulations of n points in the plane.
-- Credit: @theopavlove
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The exact even case and the asymptotic conjecture, separated

The OEIS entry states two different things about `minimum`, the least number of straight-edge
triangulations of `n` points in general position, and the pinned statement
(`OMA.S_oeis_a063544.main`) is their conjunction:

* `H1` (exact value at even arguments): `minimum (2 * h) = doubleCircleCount h` for every `h ≥ 3`.
  This is the conjecture that the double-circle configuration attains the minimum, i.e. the closed
  form `doubleCircleCount h` is an exact value, not a bound.
* `H2` (asymptotic growth): `minimum n` lies between `(sqrt 12) ^ (n - C log n)` and
  `(sqrt 12) ^ (n - c log n)` eventually, for constants `0 < c ≤ C`. This is a two-sided bound on the
  growth rate `minimum n = (sqrt 12) ^ (n - O(log n))`.

They are independent: `H1` says nothing about odd `n` and nothing about the growth constant, and `H2`
allows any constants and only holds eventually, so it is consistent with every even value being off by
a factor `(sqrt 12) ^ (O(log n))`. Splitting them lets the exact enumeration and the asymptotic bound
be attacked, or refuted, separately: a counterexample to `H1` is one `h`, and a counterexample to `H2`
is a sequence of `n` violating one of the two inequalities.
-/

namespace OMA.R_oeis_a063544_R1

open OMA.S_oeis_a063544

/-- The double-circle configuration is optimal at every even size: `minimum (2 * h) = doubleCircleCount h`. -/
def H1 : Prop :=
  ∀ h : ℕ, 3 ≤ h → (minimum (2 * h) : ℤ) = doubleCircleCount h

/-- Two-sided asymptotic growth: `minimum n = (sqrt 12) ^ (n - Θ(log n))`. -/
def H2 : Prop :=
  ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∃ N : ℕ, 3 ≤ N ∧
    ∀ n : ℕ, N ≤ n →
      (Real.sqrt 12) ^ ((n : ℝ) - C * Real.log n) ≤ (minimum n : ℝ) ∧
      (minimum n : ℝ) ≤ (Real.sqrt 12) ^ ((n : ℝ) - c * Real.log n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a063544.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a063544_R1
