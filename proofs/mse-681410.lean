import OMAStatements.S_mse_681410
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_681410.main := by
  intro G _
  refine eq_top_iff.2 fun g _ => ?_
  rw [Subgroup.mem_centralizer_iff]
  intro h hh
  exact ((Subgroup.mem_center_iff.1 hh) g).symm
