import OMAStatements.S_mo_360350
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_360350.main := by
  intro A inst k
  let f : A →ₗ[A] (Fin (k+1) → A) := {
    toFun := fun a i => if i = 0 then a else 0
    map_add' := by intro a b; ext i; by_cases hi : i = 0 <;> simp [hi]
    map_smul' := by intro r a; ext i; by_cases hi : i = 0 <;> simp [hi] }
  let g : (Fin (k+1) → A) →ₗ[A] A := {
    toFun := fun v => v 0
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  refine ⟨f, g, ?_⟩
  ext
  simp [f, g]