import OMAStatements.S_mo_227849
import Mathlib

-- Credit: @pankajarm

theorem OMA.S227849_aux.{u} : ∀ (α : Type u) [LinearOrder α] [Countable α], Nonempty (α ↪o ℚ) := by
  intro α _ _
  exact Order.embedding_from_countable_to_dense α ℚ

theorem OMA.solution : type_of% @OMA.S_mo_227849.main := OMA.S227849_aux
