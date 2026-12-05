import Mathlib

/-!
# OEIS A396354

Number of unsatisfiable 3-SAT formulas with `n` variables and 4 clauses in the multiset clause
model: a literal is a variable with a sign, a clause is a multiset of 3 literals (repetition
allowed, as in the entry's Python program), and a formula is a multiset of 4 clauses.

Conjecture (Ramin Mohammadi Masoudi, May 2026), stated in the entry's FORMULA section:
`a(n) = n * (16*n^6 + 48*n^5 + 340*n^4 + 180*n^3 + 2818*n^2 - 10011*n + 6789) / 18` for `n ≥ 1`.
A comment by Alper Ferudun (Jul 2026) sketches an argument for it; no published proof is cited.

Source: https://oeis.org/A396354
-/

namespace OMA.S_oeis_a396354

/-- A literal: variable `i`, satisfied by an assignment `σ` exactly when `σ i = b`. -/
abbrev Literal (n : ℕ) := Fin n × Bool

/-- A clause: a multiset of 3 literals. -/
abbrev Clause (n : ℕ) := Sym (Literal n) 3

/-- A formula: a multiset of 4 clauses. -/
abbrev Formula (n : ℕ) := Sym (Clause n) 4

/-- `σ` satisfies the formula when every clause contains a literal that `σ` makes true. -/
def Satisfies {n : ℕ} (σ : Fin n → Bool) (F : Formula n) : Prop :=
  ∀ c ∈ F, ∃ l ∈ c, σ l.1 = l.2

/-- A396354(n): the number of formulas no assignment satisfies. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {F : Formula n // ∀ σ : Fin n → Bool, ¬ Satisfies σ F}

theorem main : ∀ n : ℕ, 1 ≤ n →
    (a n : ℚ) = n * (16 * n ^ 6 + 48 * n ^ 5 + 340 * n ^ 4 + 180 * n ^ 3 +
      2818 * n ^ 2 - 10011 * n + 6789) / 18 := by
  sorry

end OMA.S_oeis_a396354
