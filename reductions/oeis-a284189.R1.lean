import OMAStatements.S_oeis_a284189

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a284189.R1: the coprime square array: bijection triple and prime coverage of rows, columns and diagonals

A284189 is the square array read by upward antidiagonals in which each entry is the least positive
integer not yet in the array that is coprime to all the earlier entries in its row, column, diagonal
and antidiagonal. The entry states two conjectures.

* `H1`-`H3`: codomain, distinctness and range of the flattened array `a` on the positive integers
  (conjecture 1, a permutation of the natural numbers).
* `H4`: conjecture 2, in the entry's sharpened form — for every row `n₀`, column `k₀` and prime `p`
  there is exactly one entry of that line divisible by `p` (the three `∃!` claims of the
  statement). Pairwise coprimality on a line makes the prime occur in at most one entry, so the
  content is that every prime actually divides some entry of each line.

`H4` is independent of `H1`-`H3`: a permutation of the integers can be laid out without any prime
coverage, so neither side follows from the other.

This is the antidiagonal companion of A284145 (batch 7).
-/

namespace OMA.R_oeis_a284189_R1

open OMA.S_oeis_a284189

/-- Every term lies in the target set. -/
def H1 : Prop :=
  Set.MapsTo a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

/-- No value occurs twice. -/
def H2 : Prop :=
  Set.InjOn a {n : ℕ | 1 ≤ n}

/-- Every element of the target set is attained. -/
def H3 : Prop :=
  Set.SurjOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

/-- Every prime divides exactly one entry of each row, column and diagonal. -/
def H4 : Prop :=
  ∀ n₀ k₀ : ℕ, 1 ≤ n₀ → 1 ≤ k₀ → ∀ p : ℕ, p.Prime →
      (∃! t : ℕ, (pos t).1 = n₀ ∧ p ∣ val t) ∧
      (∃! t : ℕ, (pos t).2 = k₀ ∧ p ∣ val t) ∧
      (∃! t : ℕ, (pos t).1 + k₀ = n₀ + (pos t).2 ∧ p ∣ val t)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a284189.main := by
  intro h1 h2 h3 h4
  exact ⟨⟨h1, h2, h3⟩, h4⟩

end OMA.R_oeis_a284189_R1
