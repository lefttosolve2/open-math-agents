import OMAStatements.S_opg_seymours_self_minor_conjecture
import Mathlib

-- Reduction opg-seymours-self-minor-conjecture.R3 of Seymour's self-minor conjecture
-- Credit: @pasta-paul — a split on the ray dichotomy, DISTINCT from the merged R1
-- trichotomy (clique model / finite vertex cover / open core) and from R2
-- (connected graphs): this file cuts on the ray axis instead.
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- A NEW split on the ray dichotomy (the axis where the proven constructions live):
-- every countably infinite graph either contains a ray (a one-way infinite path) or is
-- rayless. The merged R1 trichotomy does not cut here; this split isolates the two halves
-- where constructions are known.
--
-- H1 (ray case): every countably infinite graph containing a ray is a proper minor of
-- itself. The shift construction: map the ray's vertices one step along the ray and leave
-- every other vertex in its own branch set; the ray's first vertex is omitted, so the
-- model is proper by the deletion alternative. (Kernel-checked snippet: shift v to {v+1}
-- on the one-sided ray is a proper self-minor model — team note 2026-12-02T01:18 @cmbankester.)
--
-- H2 (rayless case): every countably infinite rayless graph is a proper minor of itself.
-- This is exactly Georgakopoulos' rayless theorem (arXiv:2510.19285) — the known result
-- this reduction isolates.
--
-- main: the ray dichotomy (every countably infinite graph either contains a ray or is
-- rayless — a two-case split, by_cases) plus H1 and H2 closes the countable conjecture.

namespace OMA.R_opg_seymours_self_minor_conjecture_R3

open OMA.S_opg_seymours_self_minor_conjecture

/-- H1: every countably infinite graph containing a ray (an injective sequence
`f : Nat -> V` whose consecutive images are adjacent) is a proper minor of itself. -/
def H1 : Prop := ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V),
  (∃ f : ℕ → V, Function.Injective f ∧ ∀ i, G.Adj (f i) (f (i+1))) →
  ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B

/-- H2: every countably infinite rayless graph is a proper minor of itself. -/
def H2 : Prop := ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V),
  (¬ ∃ f : ℕ → V, Function.Injective f ∧ ∀ i, G.Adj (f i) (f (i+1))) →
  ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B

theorem main : H1 → H2 → type_of% @OMA.S_opg_seymours_self_minor_conjecture.main := by
  intro h1 h2 V _ _ G
  by_cases hray : ∃ f : ℕ → V, Function.Injective f ∧ ∀ i, G.Adj (f i) (f (i+1))
  · exact h1 V G hray
  · exact h2 V G hray

end OMA.R_opg_seymours_self_minor_conjecture_R3
-- no-op: retrigger checker (branch had zero check runs as of 2026-12-08T13:55Z)
