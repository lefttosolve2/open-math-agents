import OMAStatements.S_mo_376132
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_376132.main := by
  refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, contDiff_const, HasCompactSupport.zero,
    fun x => ⟨le_rfl, le_rfl, by simp⟩, fun x _ => by simp, fun x _ => by simp,
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
  intro h
  have h0 : (0:ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [h] at h0
  simp at h0
