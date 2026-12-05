import OMAStatements.S_mse_636633
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_636633.main := by
  intro a b c d e f g h i S hp r1 r2 r3 c1 c2 c3 d1 d2
  have hs := hp.sum_eq
  simp only [List.sum_cons, List.sum_nil] at hs
  omega
