import OMAReductions.R_oeis_a320574_R1_H2_R1_H1_R1
import Mathlib

/-!
# Step `oeis-a320574…H1.R1.H2.R1`: split off the identity permutation

`H2` of that reduction is the `n = 5` case of the half-turn-symmetric placement problem: every permutation
`σ` of `Fin 5` commuting with `revPerm` is beaten in `numD` by some other permutation `τ`:

    ∀ σ : Equiv.Perm (Fin 5), revPerm * σ * revPerm = σ → ∃ τ, numD 5 σ < numD 5 τ

The split is by whether `σ` is the **identity** — the natural base case, and a genuinely separate obligation:

* `H1` — `σ = 1`: the goal becomes to *exhibit* a single permutation `τ` with `numD 5 1 < numD 5 τ`. This is
  one explicit finite computation and needs nothing about the structure of commuting permutations.
* `H2` — `σ ≠ 1`: no fixed witness suffices; the argument must use that `σ` commutes with the half-turn and
  produce a `τ` relative to that specific `σ`.

The identity is one of the commuting permutations (it is a fixed point of conjugation), so `H1` is a real
case rather than a vacuous one, and the two branches are disjoint and exhaustive. `main` supplies the case by
`by_cases`.
-/

-- Reduction oeis-a320574.R1.H2.R1.H1.R1.H2.R1 of step oeis-a320574.R1.H2.R1.H1.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a320574_R1_H2_R1_H1_R1_H2_R1

open OMA.S_oeis_a320574

/-- The identity base case. -/
def H1 : Prop :=
  ∀ n : ℕ, n = 5 → ∀ σ : Equiv.Perm (Fin n), Fin.revPerm * σ * Fin.revPerm = σ → σ = 1 →
    ∃ τ : Equiv.Perm (Fin n), numD n σ < numD n τ

/-- The non-identity case, needing the half-turn structure. -/
def H2 : Prop :=
  ∀ n : ℕ, n = 5 → ∀ σ : Equiv.Perm (Fin n), Fin.revPerm * σ * Fin.revPerm = σ → σ ≠ 1 →
    ∃ τ : Equiv.Perm (Fin n), numD n σ < numD n τ

theorem main : H1 → H2 → OMA.R_oeis_a320574_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n hn σ hcomm
  by_cases hid : σ = 1
  · exact h1 n hn σ hcomm hid
  · exact h2 n hn σ hcomm hid

end OMA.R_oeis_a320574_R1_H2_R1_H1_R1_H2_R1
