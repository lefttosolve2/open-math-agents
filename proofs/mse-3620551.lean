import OMAStatements.S_mse_3620551
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3620551.main := by
  intro a b c ha hb hc h1 h2 h3 hs
  have hp : 0 < (1 / 2 - a) * (1 / 2 - b) * (1 / 2 - c) := mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hc' : c = 1 - a - b := by linarith
  subst hc'
  nlinarith [hp]
