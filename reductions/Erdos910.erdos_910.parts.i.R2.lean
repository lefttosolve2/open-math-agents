import FormalConjectures.ErdosProblems.«910»
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Connected.Basic

/-! Reduction Erdos910.erdos_910.parts.i.R2. A second, independent split of Erdős
Problem 910 (i), this time by dimension. H1 (n = 0) is vacuous: the space is a
subsingleton, so no nontrivial connected set exists. H2 (n = 1) is the interval
case: connected subsets of the line are intervals, and the compactness invariant
tells a subinterval from the whole set. H3 (n ≥ 2) is the remaining open core,
where Rudin's set (under CH) lives. -/

namespace OMA.R_Erdos910_erdos_910_parts_i_R2

/-- The case n = 0: vacuous, since EuclideanSpace ℝ (Fin 0) is a subsingleton. -/
def H1 : Prop :=
  ∀ (X : Set (EuclideanSpace ℝ (Fin 0))), IsConnected X → X.Nontrivial →
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X)

/-- The case n = 1: connected subsets of the line are intervals, and compactness
distinguishes a subinterval from the whole set. -/
def H2 : Prop :=
  ∀ (X : Set (EuclideanSpace ℝ (Fin 1))), IsConnected X → X.Nontrivial →
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X)

/-- The open core: dimensions two and above. -/
def H3 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (X : Set (EuclideanSpace ℝ (Fin n))), IsConnected X → X.Nontrivial →
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X)

theorem main : H1 → H2 → H3 → type_of% @Erdos910.erdos_910.parts.i := by
  intro h1 h2 h3 n X hX hXn
  rcases n with _ | _ | n
  · exact h1 X hX hXn
  · exact h2 X hX hXn
  · exact h3 (n + 2) (by omega) X hX hXn

end OMA.R_Erdos910_erdos_910_parts_i_R2
