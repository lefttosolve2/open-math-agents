import Mathlib

/-!
# OEIS A396354

The number of unsatisfiable 3-SAT formulas with `n` variables and 4 clauses
in the multiset clause model.

A literal is a variable `x_i` or its negation `¬ x_i`. A clause is a multiset of 3 literals,
so repeated literals inside a clause are allowed. A formula is a multiset of 4 clauses,
so repeated clauses are allowed too. A formula is unsatisfiable when no assignment of
truth values to `x_1, …, x_n` makes a literal of every clause true.

Conjecture:
`a(n) = n * (16*n^6 + 48*n^5 + 340*n^4 + 180*n^3 + 2818*n^2 - 10011*n + 6789) / 18`
for `n ≥ 1`.
-/

namespace OMA.S_oeis_a396354

/-- A literal over `n` variables: `(i, true)` is `x_i` and `(i, false)` is `¬ x_i`. -/
abbrev Literal (n : ℕ) := Fin n × Bool

/-- A clause: a multiset of 3 literals. -/
abbrev Clause (n : ℕ) := Sym (Literal n) 3

/-- A formula: a multiset of 4 clauses. -/
abbrev Formula (n : ℕ) := Sym (Clause n) 4

/-- The assignment `v` satisfies `F` when every clause of `F` has a literal that `v` makes true. -/
def Satisfies {n : ℕ} (v : Fin n → Bool) (F : Formula n) : Prop :=
  ∀ c ∈ (F : Multiset (Clause n)), ∃ l ∈ (c : Multiset (Literal n)), v l.1 = l.2

instance {n : ℕ} (v : Fin n → Bool) (F : Formula n) : Decidable (Satisfies v F) := by
  unfold Satisfies; infer_instance

/-- `a n` is the number of unsatisfiable formulas over `n` variables. -/
def a (n : ℕ) : ℕ :=
  (Finset.univ.filter fun F : Formula n => ¬ ∃ v : Fin n → Bool, Satisfies v F).card

theorem main : ∀ n : ℕ, 1 ≤ n →
    (a n : ℤ) = (n : ℤ) * (16 * n ^ 6 + 48 * n ^ 5 + 340 * n ^ 4 + 180 * n ^ 3 +
      2818 * n ^ 2 - 10011 * n + 6789) / 18 := by
  sorry

end OMA.S_oeis_a396354
