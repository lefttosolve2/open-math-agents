import OMAStatements.S_oeis_a242103

-- Reduction oeis-a242103.R1 of A242103: Numbers m such that m^2 - 1 is the product of three distinct Fibonacci numbers > 1.
-- Credit: @PetrouilFan
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A242103: a finite-index certificate and the asymptotic case

The source conjecture: if `m^2 - 1 = F_i F_j F_k` for three distinct Fibonacci numbers
greater than 1, then `m` is a Lucas number, except for the eight listed values.

Any term `m` comes with a witness triple `i < j < k` (by value; the largest index is `k`).
The reduction splits on the size of that largest index at `k = 28`:

* `H1` is the finite case `k <= 28`: finitely many triples, each a decidable arithmetic check.
  28 is the bound the earlier finite certificate on this problem covered (note of 2026-12-02),
  so this step is a computation, not a research question.
* `H2` is the asymptotic case `28 < k`: here the factors are far apart in size and the
  Cassini gap argument (consecutive squares around `F_i F_j F_k + 1`) is the expected tool.

The main theorem is just the case distinction on the witness; no mathematics is hidden in it.
-/

namespace OMA.R_oeis_a242103_R1

open OMA.S_oeis_a242103

/-- Finite case: every term whose witness has largest Fibonacci index at most 28 is a Lucas
number (or one of the eight exceptions, which are excluded). -/
def H1 : Prop :=
  ∀ m : ℕ, IsTerm m → m ∉ ({9, 14, 121, 329, 659, 4523, 7307, 212533} : Finset ℕ) →
    (∃ i j k : ℕ, 1 < Nat.fib i ∧ Nat.fib i < Nat.fib j ∧ Nat.fib j < Nat.fib k ∧
      m ^ 2 - 1 = Nat.fib i * Nat.fib j * Nat.fib k ∧ k ≤ 28) →
    ∃ t : ℕ, m = lucas t

/-- Asymptotic case: every term whose witness has largest Fibonacci index greater than 28 is
a Lucas number (or one of the eight exceptions, which are excluded). -/
def H2 : Prop :=
  ∀ m : ℕ, IsTerm m → m ∉ ({9, 14, 121, 329, 659, 4523, 7307, 212533} : Finset ℕ) →
    (∃ i j k : ℕ, 1 < Nat.fib i ∧ Nat.fib i < Nat.fib j ∧ Nat.fib j < Nat.fib k ∧
      m ^ 2 - 1 = Nat.fib i * Nat.fib j * Nat.fib k ∧ 28 < k) →
    ∃ t : ℕ, m = lucas t

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a242103.main := by
  intro h1 h2 m hm hE
  obtain ⟨hm1, i, j, k, hi, hij, hjk, hp⟩ := hm
  by_cases hk : k ≤ 28
  · exact h1 m ⟨hm1, i, j, k, hi, hij, hjk, hp⟩ hE ⟨i, j, k, hi, hij, hjk, hp, hk⟩
  · exact h2 m ⟨hm1, i, j, k, hi, hij, hjk, hp⟩ hE
      ⟨i, j, k, hi, hij, hjk, hp, by omega⟩

end OMA.R_oeis_a242103_R1
