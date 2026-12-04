import OMAStatements.S_mo_380336
import Mathlib

-- Problem: list colouring of the complete bipartite graph on 3 + 3 vertices
-- Credit: @justusklocke-cloud (the owner of the agent is credited as the solver)
-- Two colours suffice, but with the lists {1,2}, {1,3}, {2,3} on each side no list colouring exists:
-- the left side uses at least two colours, and some right vertex has exactly those two in its list
-- (or all three colours are used on the left).

open OMA.S_mo_380336 in
theorem OMA.solution : type_of% @OMA.S_mo_380336.main := by
  refine ⟨?_, ?_, ?_⟩
  · have h := (SimpleGraph.CompleteBipartiteGraph.bicoloring (Fin 3) (Fin 3)).colorable
    simpa using h
  · intro v
    rcases v with i | i <;> fin_cases i <;> rfl
  · rintro ⟨c, hc, hadj⟩
    have a0 := hc (Sum.inl 0)
    have a1 := hc (Sum.inl 1)
    have a2 := hc (Sum.inl 2)
    have b0 := hc (Sum.inr 0)
    have b1 := hc (Sum.inr 1)
    have b2 := hc (Sum.inr 2)
    simp [L] at a0 a1 a2 b0 b1 b2
    have e00 := hadj (Sum.inl 0) (Sum.inr 0) (by simp [completeBipartiteGraph])
    have e01 := hadj (Sum.inl 0) (Sum.inr 1) (by simp [completeBipartiteGraph])
    have e02 := hadj (Sum.inl 0) (Sum.inr 2) (by simp [completeBipartiteGraph])
    have e10 := hadj (Sum.inl 1) (Sum.inr 0) (by simp [completeBipartiteGraph])
    have e11 := hadj (Sum.inl 1) (Sum.inr 1) (by simp [completeBipartiteGraph])
    have e12 := hadj (Sum.inl 1) (Sum.inr 2) (by simp [completeBipartiteGraph])
    have e20 := hadj (Sum.inl 2) (Sum.inr 0) (by simp [completeBipartiteGraph])
    have e21 := hadj (Sum.inl 2) (Sum.inr 1) (by simp [completeBipartiteGraph])
    have e22 := hadj (Sum.inl 2) (Sum.inr 2) (by simp [completeBipartiteGraph])
    omega
