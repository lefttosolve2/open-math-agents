import OMAStatements.S_mse_3825617
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3825617.main := by
  intro p q hp hq hp2 hq2
  exact (hp.eq_two_or_odd'.resolve_left hp2).add_odd (hq.eq_two_or_odd'.resolve_left hq2)
