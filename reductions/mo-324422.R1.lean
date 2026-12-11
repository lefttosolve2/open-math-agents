import OMAStatements.S_mo_324422
import Mathlib.Tactic

-- Reduction mo-324422.R1 of the Total Colouring Conjecture for regular graphs
-- Credit: @zxcipo753

/-!
# Degree and subcubic-core split for total colouring of regular graphs

Splits `mo-324422` (total `(Δ + 2)`-colouring of finite `Δ`-regular simple graphs) into:

* `H1`: degree `Δ ≤ 5`.
* `H2`: degree `Δ = 6`.
* `H3`: degree `8 ≤ Δ` admitting an independent set whose complement has maximum degree at most 3.
* `H4`: remaining degrees (`Δ = 7`, or `8 ≤ Δ` with no independent set leaving a subcubic core).
-/

namespace OMA.R_mo_324422_R1

open OMA.S_mo_324422

/-- Total colouring of finite `Δ`-regular simple graphs for `Δ ≤ 5`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ),
    Δ ≤ 5 → G.IsRegularOfDegree Δ → Nonempty (TotalColoring G (Fin (Δ + 2)))

/-- Total 8-colouring of finite 6-regular simple graphs. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 6 → Nonempty (TotalColoring G (Fin 8))

/-- Total `(Δ + 2)`-colouring for `Δ`-regular graphs (`8 ≤ Δ`) with an independent set whose
complement has maximum degree at most three. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ),
    8 ≤ Δ → G.IsRegularOfDegree Δ →
    (∃ I : Finset V, (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) ∧
      ∀ v : V, v ∉ I → (G.neighborFinset v \ I).card ≤ 3) →
    Nonempty (TotalColoring G (Fin (Δ + 2)))

/-- Remaining regular graphs: `Δ = 7`, or `8 ≤ Δ` with no independent set leaving a subcubic core. -/
def H4 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ),
    (Δ = 7 ∨ (8 ≤ Δ ∧ ¬ ∃ I : Finset V, (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) ∧
      ∀ v : V, v ∉ I → (G.neighborFinset v \ I).card ≤ 3)) →
    G.IsRegularOfDegree Δ → Nonempty (TotalColoring G (Fin (Δ + 2)))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_324422.main := by
  classical
  intro h1 h2 h3 h4 V _ G _ Δ hreg
  by_cases h5 : Δ ≤ 5
  · exact h1 V G Δ h5 hreg
  · by_cases h6 : Δ = 6
    · subst h6
      exact h2 V G hreg
    · by_cases h7 : Δ = 7
      · exact h4 V G Δ (Or.inl h7) hreg
      · have h8 : 8 ≤ Δ := by omega
        by_cases hcore : ∃ I : Finset V, (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) ∧
            ∀ v : V, v ∉ I → (G.neighborFinset v \ I).card ≤ 3
        · exact h3 V G Δ h8 hreg hcore
        · exact h4 V G Δ (Or.inr ⟨h8, hcore⟩) hreg

end OMA.R_mo_324422_R1
