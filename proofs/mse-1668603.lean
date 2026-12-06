import OMAStatements.S_mse_1668603
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1668603.main := by
  intro a b s p hs hp
  refine ⟨s ^ 2 - 2 * p, ?_⟩
  have h := (hs.pow 2).sub (hp.const_mul 2)
  exact h.congr (fun n => by ring)
