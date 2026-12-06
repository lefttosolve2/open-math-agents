import OMAStatements.S_mse_2764486
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2764486.main := by
  intro f g a b hab hf hg
  have hm : IntervalIntegrable (fun x => max (f x) (g x)) MeasureTheory.volume a b :=
    And.intro (hf.1.sup hg.1) (hf.2.sup hg.2)
  refine ⟨hm, max_le ?_ ?_⟩
  · exact intervalIntegral.integral_mono_on hab hf hm (fun x _ => le_max_left _ _)
  · exact intervalIntegral.integral_mono_on hab hg hm (fun x _ => le_max_right _ _)
