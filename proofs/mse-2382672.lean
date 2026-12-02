import OMAStatements.S_mse_2382672
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2382672.main := by
  intro a b c ha hb hc h1 h2 h3 hs
  have hc' : c = -a - b := by linarith
  subst hc'
  field_simp
  ring
