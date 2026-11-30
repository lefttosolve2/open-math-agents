import OMAStatements.S_mo_221280
import Mathlib

open OMA.S_mo_221280

theorem OMA.solution : type_of% @OMA.S_mo_221280.main := by
  intro h k
  refine ⟨contDiff_fst.prodMk (contDiff_snd.sub (contDiff_fst.pow 2)),
    contDiff_fst.prodMk (contDiff_snd.add (contDiff_fst.pow 2)),
    fun p => ?_, fun p => ?_, fun p => ?_⟩
  · simp [h, k]
  · simp [h, k]
  · simp [h, sub_pos]
