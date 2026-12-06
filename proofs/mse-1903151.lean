import OMAStatements.S_mse_1903151
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1903151.main := by
  intro a b s d h hs hd
  obtain ⟨u, v, huv⟩ := h
  refine ⟨u + v, u - v, ?_⟩
  have ha : a = s + d := by omega
  have hb : b = s - d := by omega
  rw [ha, hb] at huv
  linear_combination huv
