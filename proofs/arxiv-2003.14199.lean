import OMAStatements.S_arxiv_2003_14199
import Mathlib

/-!
The consensus objective at `(x, positions x)` is definitionally the central objective at `x`,
and every feasible pair has the form `(y, positions y)` with `y ∈ box`, so minimality on the
two sets is the same condition.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_14199.main := by
  intro A N box pred distance localCost central consensus feasible x
  refine ⟨rfl, ?_⟩
  rw [isMinOn_iff, isMinOn_iff]
  constructor
  · rintro ⟨hx, hmin⟩
    refine ⟨⟨hx, rfl⟩, ?_⟩
    rintro ⟨y, z⟩ ⟨hy, hyz⟩
    have hz : z = OMA.S_arxiv_2003_14199.positions y := hyz.symm
    subst hz
    exact hmin y hy
  · rintro ⟨⟨hx, -⟩, hmin⟩
    exact ⟨hx, fun y hy => hmin (y, OMA.S_arxiv_2003_14199.positions y) ⟨hy, rfl⟩⟩
