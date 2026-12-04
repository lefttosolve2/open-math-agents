import OMAStatements.S_mo_360350
import Mathlib

open scoped BigOperators

 theorem OMA.solution : type_of% @OMA.S_mo_360350.main := by
  intro A _ k
  let f : A →ₗ[A] (Fin (k+1) → A) :=
    { toFun := fun a => fun i => if i = 0 then a else 0
      map_add' := by
        intro x y
        funext i
        by_cases h : i = 0 <;> simp [h]
      map_smul' := by
        intro c x
        funext i
        by_cases h : i = 0 <;> simp [h] }
  let g : (Fin (k+1) → A) →ₗ[A] A :=
    { toFun := fun v => v 0
      map_add' := by intro x y; rfl
      map_smul' := by intro c x; rfl }
  refine ⟨f, g, ?_⟩
  ext x
  rfl
