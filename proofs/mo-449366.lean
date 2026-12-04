import OMAStatements.S_mo_449366
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_449366.main := by
  intro f n w x hf hw hsum
  simpa only [smul_eq_mul] using
    hf.map_sum_le (t := Finset.univ) (fun i _ => hw i) hsum (fun i _ => Set.mem_univ (x i))
