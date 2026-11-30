import OMAStatements.S_mo_487232
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_487232.main := by
  intro n u hu
  have h : {p : EuclideanSpace ℝ (Fin n) × ℝ | p.2 = u p.1} = Set.range (fun x => (x, u x)) := by
    ext ⟨x, y⟩
    constructor
    · intro hxy
      simp only [Set.mem_setOf_eq] at hxy
      exact ⟨x, by rw [hxy]⟩
    · rintro ⟨z, hz⟩
      simp only [Prod.mk.injEq] at hz
      obtain ⟨rfl, rfl⟩ := hz
      exact rfl
  rw [h]
  exact isPathConnected_range (continuous_id.prodMk hu)
