import OMAStatements.S_mse_1184981
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1184981.main := by
  intro G _ a b hab h x y
  have hc : ∀ u ∈ ({a, b} : Set G), ∀ v ∈ ({a, b} : Set G), u * v = v * u := by
    intro u hu v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> first | rfl | exact hab | exact hab.symm
  letI := Subgroup.closureCommGroupOfComm hc
  have hx : x ∈ Subgroup.closure ({a, b} : Set G) := by rw [h]; trivial
  have hy : y ∈ Subgroup.closure ({a, b} : Set G) := by rw [h]; trivial
  exact congrArg Subtype.val (mul_comm (⟨x, hx⟩ : Subgroup.closure ({a, b} : Set G)) ⟨y, hy⟩)
