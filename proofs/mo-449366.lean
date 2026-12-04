import OMAStatements.S_mo_449366
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_449366.main := by
  intro f n w x hf hw hs
  exact hf.map_sum_le (fun i _ => hw i) hs (fun i _ => Set.mem_univ (x i))
