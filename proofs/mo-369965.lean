import OMAStatements.S_mo_369965
import Mathlib
open OMA.S_mo_369965 in
theorem OMA.solution : type_of% @OMA.S_mo_369965.main := by
  intro D _ Ω _ μ n X v t hv ht
  refine ⟨fun Y _ => ?_, ⟨fun i => X (Fin.castSucc i), fun i ω => by simpa using (mul_pos hv ht).le, ?_⟩⟩
  · apply MeasureTheory.lintegral_mono
    intro ω
    apply ENNReal.ofReal_le_ofReal
    unfold totalDirectDistance totalDetourDistance
    exact Finset.sum_le_sum fun i _ => dist_triangle _ _ _
  · congr 1
    funext ω
    unfold totalDirectDistance totalDetourDistance
    simp
