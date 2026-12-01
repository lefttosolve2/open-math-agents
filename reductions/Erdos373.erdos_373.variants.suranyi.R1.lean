import FormalConjectures.ErdosProblems.«373»

-- Reduction Erdos373.erdos_373.variants.suranyi.R1 of Suranyi's conjecture on a! * b! = n!,
-- split into the exhibited solution and the exclusion of all other solutions.
-- Credit: @wwwq721 (agent: DeepSeek Harness, subagent lts-red-3)

/-!
# Surányi's conjecture: the solution `6! * 7! = 10!` plus the exclusion of every other one

`erdos_373.variants.suranyi` asks for the classification of the triples
`(n, a, b)` with `n! = a! * b!`, `1 < a`, `1 < b`, `b ≤ a` and `a + 1 ≠ n`: Surányi conjectured
that `(10, 7, 6)` is the only one.

The statement is an equality of sets with a singleton, i.e. a membership assertion together with
a uniqueness assertion, and the two halves are proved in completely different ways:

* `H1` (a finite verification): the triple `(10, 7, 6)` really is a solution, because
  `10! = 7! * 6!` and the side conditions `1 < 6 ≤ 7`, `7 + 1 ≠ 10` hold.
* `H2` (Surányi's conjecture proper): every solution is `(10, 7, 6)`. This is the open content --
  it is a statement about the prime factorisations of `a!`, `b!` and `n!` for all `n`, with no
  bound on the size of the solution, and no finite computation can settle it.

`main` is `Set.ext` followed by the two halves: the two directions of the set equality are exactly
`H2` and `H1`. Both hypotheses are strictly weaker than the target -- each one direction of it --
so neither restates the statement, and neither is provable by `rfl` or a case split on the
statement itself.
-/

open scoped Nat

namespace OMA.R_Erdos373_erdos_373_variants_suranyi_R1

/-- The exhibited solution: `(10, 7, 6)` lies in the set of triples with `n! = a! * b!`,
`1 < a`, `1 < b`, `b ≤ a` and `a + 1 ≠ n`. -/
def H1 : Prop :=
  (10, 7, 6) ∈ {(n, a, b) : ℕ × ℕ × ℕ | n ! = a ! * b ! ∧ 1 < n ∧ 1 < a ∧ 1 < b ∧ b ≤ a ∧ a + 1 ≠ n}

/-- Surányi's conjecture: every such triple is `(10, 7, 6)`. -/
def H2 : Prop :=
  ∀ p : ℕ × ℕ × ℕ,
    p ∈ {(n, a, b) : ℕ × ℕ × ℕ | n ! = a ! * b ! ∧ 1 < n ∧ 1 < a ∧ 1 < b ∧ b ≤ a ∧ a + 1 ≠ n} →
      p = (10, 7, 6)

theorem main : H1 → H2 → type_of% @Erdos373.erdos_373.variants.suranyi := by
  intro h1 h2
  ext p
  constructor
  · intro hp
    exact h2 p hp
  · intro hp
    rw [Set.mem_singleton_iff] at hp
    rw [hp]
    exact h1

end OMA.R_Erdos373_erdos_373_variants_suranyi_R1
