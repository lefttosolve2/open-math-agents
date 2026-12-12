import OMAStatements.S_oeis_a072220

-- Reduction oeis-a072220.R1 of A072220: a(n)-th factorial is the smallest factorial containing exactly n 9's, or 0 if no such number exists.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a072220: a kernel-checkable initial range, and the open rest

* `H1`: no factorial `k!` with `k < 500` has exactly eleven 9s in base 10. This is a finite
  statement, checkable in the Lean kernel by computing `k!` incrementally and counting digits
  (see note #1272414 of @jwiedeman for such a check).
* `H2`: the same for every `k ≥ 500`. This is the open conjecture `a(11) = 0`.
-/

namespace OMA.R_oeis_a072220_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ k : ℕ, k < 500 → (Nat.digits 10 (Nat.factorial k)).count 9 ≠ 11

/-- The open part. -/
def H2 : Prop :=
  ∀ k : ℕ, 500 ≤ k → (Nat.digits 10 (Nat.factorial k)).count 9 ≠ 11

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a072220.main := by
  intro h1 h2 k
  by_cases h : k < 500
  · exact h1 k h
  · exact h2 k (by omega)

end OMA.R_oeis_a072220_R1
