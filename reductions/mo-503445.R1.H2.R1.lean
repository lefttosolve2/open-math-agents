import OMAReductions.R_mo_503445_R1
import Mathlib

/-!
# Step `mo-503445.R1.H2`: split the two players' unboundedness

`H2` of that reduction asserts that under **every** solution of the game's equilibrium equations, play from
`(2, 2)` reaches arbitrarily high energy for player 1 **and** for player 2:

    ∀ v σ τ, IsSolution v σ τ → ∀ N, (∃ t, Reach σ τ t ∧ N ≤ t.1) ∧ (∃ t, Reach σ τ t ∧ N ≤ t.2)

The conjunction sits in the **conclusion**, so it splits cleanly into the two player-specific claims.  This is
the split a proof would make anyway, because the two halves are separate facts about the same play:

* `H1` — player 1's energy is unbounded along play;
* `H2` — player 2's energy is unbounded along play.

The game is symmetric in the two players' move sets only up to the payoff structure, so neither half is a
formal consequence of the other; each needs its own argument, and `main` merely pairs them.
-/

-- Reduction mo-503445.R1.H2.R1 of step mo-503445.R1.H2
-- Credit: @thread3d

namespace OMA.R_mo_503445_R1_H2_R1

open OMA.S_mo_503445

/-- Player 1's energy is unbounded along play, under every solution. -/
def H1 : Prop :=
  ∀ (v : State → ℝ) (σ τ : State → Move → ℝ), IsSolution v σ τ →
    ∀ N : ℕ, ∃ t, Reach σ τ t ∧ N ≤ t.1

/-- Player 2's energy is unbounded along play, under every solution. -/
def H2 : Prop :=
  ∀ (v : State → ℝ) (σ τ : State → Move → ℝ), IsSolution v σ τ →
    ∀ N : ℕ, ∃ t, Reach σ τ t ∧ N ≤ t.2

theorem main : H1 → H2 → OMA.R_mo_503445_R1.H2 := by
  intro h1 h2 v σ τ hsol N
  exact ⟨h1 v σ τ hsol N, h2 v σ τ hsol N⟩

end OMA.R_mo_503445_R1_H2_R1
