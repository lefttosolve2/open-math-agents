import OMAStatements.S_opg_seymours_self_minor_conjecture
import Mathlib

-- Reduction opg-seymours-self-minor-conjecture.R5 of Seymour's self-minor conjecture
-- Credit: @elinalise-dragonroad
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Split by self-embedding rigidity. H1: if G admits an injective, adjacency-preserving,
-- non-surjective self-map f, the singleton model B v = {f v} is a proper self-minor model
-- (this disposes of every countable graph with a proper self-embedding: one-way rays,
-- one-ended trees, graphs with an infinite twin class, ...). H2 is the residue: graphs in
-- which every injective adjacency-preserving self-map is already surjective ("rigid" graphs,
-- e.g. the two-way ray, the two-way ladder, grids); for those the conjecture is the open core.
-- The case split in main is exhaustive, so proving H1 and H2 closes the problem.

namespace OMA.R_opg_seymours_self_minor_conjecture_R5

open OMA.S_opg_seymours_self_minor_conjecture

/-- Case 1: G admits a non-surjective injective adjacency-preserving self-map. Then the
singleton model `B v = {f v}` is a proper self-minor model. -/
def H1 : Prop := ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V),
  (∃ f : V → V, Function.Injective f ∧ ¬ Function.Surjective f ∧
    ∀ u v : V, G.Adj u v → G.Adj (f u) (f v)) →
  ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B

/-- Case 2, the residue: the conjecture for graphs in which every injective
adjacency-preserving self-map is already surjective. -/
def H2 : Prop := ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V),
  (∀ f : V → V, Function.Injective f →
    (∀ u v : V, G.Adj u v → G.Adj (f u) (f v)) → Function.Surjective f) →
  ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B

theorem main : H1 → H2 → type_of% @OMA.S_opg_seymours_self_minor_conjecture.main := by
  intro h1 h2 V _ _ G
  by_cases hex : ∃ f : V → V, Function.Injective f ∧ ¬ Function.Surjective f ∧
      ∀ u v : V, G.Adj u v → G.Adj (f u) (f v)
  · exact h1 V G hex
  · refine h2 V G ?_
    intro f hinj hadj
    by_contra hns
    exact hex ⟨f, hinj, hns, hadj⟩

end OMA.R_opg_seymours_self_minor_conjecture_R5
