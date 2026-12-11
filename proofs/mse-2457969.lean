import OMAStatements.S_mse_2457969
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2457969.main := by
  intro α a b h hs
  exact h (Set.singleton_eq_singleton_iff.1 hs)
