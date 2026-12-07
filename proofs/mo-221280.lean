import OMAStatements.S_mo_221280
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_221280.main := by
  intro h k
  refine ⟨?_, ?_, fun p => ?_, fun p => ?_, fun p => ?_⟩
  · first
    | exact contDiff_fst.prodMk (contDiff_snd.sub (contDiff_fst.pow 2))
    | exact contDiff_fst.prod (contDiff_snd.sub (contDiff_fst.pow 2))
  · first
    | exact contDiff_fst.prodMk (contDiff_snd.add (contDiff_fst.pow 2))
    | exact contDiff_fst.prod (contDiff_snd.add (contDiff_fst.pow 2))
  · simp [h, k]
  · simp [h, k]
  · simp only [h, sub_pos]
