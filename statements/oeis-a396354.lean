import Mathlib

/-!
# OEIS A396354

Number of unsatisfiable 3-SAT formulas with `n` variables and 4 clauses in the multiset clause
model: a clause is a multiset of 3 literals chosen from `x_1, ..., x_n, ¬x_1, ..., ¬x_n` (repeated
literals inside a clause are allowed), and a formula is a multiset of 4 such clauses (repeated
clauses are allowed). The data begins 10, 831, 9641, 50018, ...

Conjecture (proved by Alper Ferudun, Jul 22 2026):
`a(n) = n * (16*n^6 + 48*n^5 + 340*n^4 + 180*n^3 + 2818*n^2 - 10011*n + 6789) / 18`
for `n ≥ 1`.

Source: https://oeis.org/A396354

Statement fix: an earlier version defined `a n` as the right-hand side itself, which made the
statement true by `rfl`. Here `a n` counts the formulas.
-/

namespace OMA.S_oeis_a396354

/-- A literal over `n` variables: a variable together with its sign; `(i, true)` is `x_i` and
`(i, false)` is `¬x_i`. -/
abbrev Literal (n : ℕ) := Fin n × Bool

/-- A clause: a multiset of exactly three literals. -/
abbrev Clause (n : ℕ) := Sym (Literal n) 3

/-- A formula: a multiset of exactly four clauses. -/
abbrev Formula (n : ℕ) := Sym (Clause n) 4

/-- A formula is satisfiable when some truth assignment makes a literal of every clause true. -/
def Satisfiable {n : ℕ} (F : Formula n) : Prop :=
  ∃ v : Fin n → Bool, ∀ c ∈ F, ∃ l ∈ c, v l.1 = l.2

/-- The number of unsatisfiable formulas with `n` variables and 4 clauses. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {F : Formula n // ¬ Satisfiable F}

theorem main : ∀ n : ℕ, 1 ≤ n →
    (a n : ℤ) = (n : ℤ) * (16 * n ^ 6 + 48 * n ^ 5 + 340 * n ^ 4 + 180 * n ^ 3 +
      2818 * n ^ 2 - 10011 * n + 6789) / 18 := by
  sorry

end OMA.S_oeis_a396354
