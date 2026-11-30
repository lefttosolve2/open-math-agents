import FormalConjectures.OEIS.«218585»

-- Reduction OeisA218585.conjecture_2.R2 of Partitions $n = x + y$ with $x^2 - x y + y^2$ prime — conjecture 2
-- Credit: @jackjusko
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Tabulated range and open tail for the Seidov form $n x + (n - x)^2$

For each $13 \le n \le 200$ a direct search finds $x \le 21$ with $3x < n$ and
$n x + (n-x)^2$ prime; the largest value produced is $39409$, so every witness
is certifiable by trial division below $201$. The tail above $200$ is the open
part of the conjecture.
-/

namespace OMA.R_OeisA218585_conjecture_2_R2

/-- Witnessed range: every $13 \le n \le 200$ has a small prime-producing split. -/
def H1 : Prop :=
  ∀ n : ℕ, 13 ≤ n → n ≤ 200 →
    ∃ x : ℕ, 0 < x ∧ 3 * x < n ∧ Nat.Prime (n * x + (n - x) ^ 2)

/-- Open tail: every $n > 200$ has a prime-producing split. -/
def H2 : Prop :=
  ∀ n : ℕ, 200 < n →
    ∃ x : ℕ, 0 < x ∧ 3 * x < n ∧ Nat.Prime (n * x + (n - x) ^ 2)

theorem main : H1 → H2 → type_of% @OeisA218585.conjecture_2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 201 with h | h
  · exact h1 n (by omega) (by omega)
  · exact h2 n (by omega)

end OMA.R_OeisA218585_conjecture_2_R2
