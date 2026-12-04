import OMAStatements.S_mo_487232
import Mathlib

-- The graph is the range of the continuous map x -> (x, u x) on a path-connected space.

theorem OMA.solution : type_of% @OMA.S_mo_487232.main := by
  intro n u hu
  have h : {p : EuclideanSpace ℝ (Fin n) × ℝ | p.2 = u p.1}
      = Set.range (fun x : EuclideanSpace ℝ (Fin n) => (x, u x)) := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_range]
    constructor
    · intro hp
      exact ⟨p.1, Prod.ext rfl hp.symm⟩
    · rintro ⟨x, rfl⟩
      rfl
  rw [h]
  exact isPathConnected_range (continuous_id.prodMk hu)
