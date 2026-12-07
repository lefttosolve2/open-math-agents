import OMAStatements.S_oeis_a284145

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a284145.R1: the coprime triangle: bijection triple and prime coverage of columns and diagonals

A284145 is the triangle read by rows in which each entry is the least positive integer not yet in
the triangle that is coprime to all earlier entries in its row, column, diagonal and antidiagonal.
The entry states two conjectures.

* `H1`-`H3`: codomain, distinctness and range of the flattened triangle `a` on the positive
  integers (conjecture 1, a permutation of the natural numbers).
* `H4`: the two coverage claims of conjecture 2 together — every prime divides some term of column
  `k` for each `k ≥ 1`, and every prime divides some term of each diagonal.

The entries of one column (or diagonal) are pairwise coprime, so each prime can occur in at most one
of them; `H4` is the coverage statement of conjecture 2 and is independent of `H1`-`H3`.
-/

namespace OMA.R_oeis_a284145_R1

open OMA.S_oeis_a284145

/-- Every term lies in the target set. -/
def H1 : Prop :=
  Set.MapsTo a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

/-- No value occurs twice. -/
def H2 : Prop :=
  Set.InjOn a {n : ℕ | 1 ≤ n}

/-- Every element of the target set is attained. -/
def H3 : Prop :=
  Set.SurjOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

/-- Every prime divides some term of each column and of each diagonal. -/
def H4 : Prop :=
  (∀ k : ℕ, 1 ≤ k → ∀ p : ℕ, p.Prime → ∃ t : ℕ, (pos t).2 = k ∧ p ∣ val t) ∧
      (∀ d : ℕ, 1 ≤ d → ∀ p : ℕ, p.Prime → ∃ t : ℕ, (pos t).1 + 1 = (pos t).2 + d ∧ p ∣ val t)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a284145.main := by
  intro h1 h2 h3 h4
  exact ⟨⟨h1, h2, h3⟩, h4⟩

end OMA.R_oeis_a284145_R1
