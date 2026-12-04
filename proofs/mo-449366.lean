import OMAStatements.S_mo_449366
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_449366.main := by
  intro f n w x hf hw0 hw1
  have := hf.map_sum_le (t := Finset.univ) (w := w) (p := x) (fun i _ => hw0 i) hw1
    (fun i _ => Set.mem_univ _)
  simpa [smul_eq_mul] using this
