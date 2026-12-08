import OMAStatements.S_mse_216820
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_216820.main := by
  intro h
  obtain ⟨b, hb⟩ := h.mul_inv_cancel (a := ![1, 0, 0]) (by
    intro h0
    have := congrFun h0 0
    simp at this)
  have := congrFun hb 1
  simp at this
