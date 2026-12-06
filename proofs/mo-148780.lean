import OMAStatements.S_mo_148780
import Mathlib

open OMA.S_mo_148780

theorem OMA.solution : type_of% @OMA.S_mo_148780.main := by
  refine ⟨fun x y z => ?_, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩
  unfold f₁ f; ring
