import OMAStatements.S_mo_227849
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Order.CountableDenseLinearOrder

open OMA.S_mo_227849

theorem OMA.solution : type_of% @OMA.S_mo_227849.main := by
  intro α _ _
  exact Order.embedding_from_countable_to_dense α ℚ
