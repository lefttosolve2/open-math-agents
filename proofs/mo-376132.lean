import OMAStatements.S_mo_376132
import Mathlib

open Set

theorem OMA.solution : type_of% @OMA.S_mo_376132.main := by
  refine ⟨(fun _ : ℝ => 0), (fun _ : ℝ => 0), (fun _ : ℝ => 0), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · fun_prop
  · simp [HasCompactSupport, tsupport]
  · intro x
    simp
  · intro x hx
    simp
  · intro x hx
    simp
  · intro x hx
    constructor <;> linarith [hx.1, hx.2]
  · intro h
    have hz : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by norm_num
    rw [h] at hz
    exact (lt_irrefl (0 : ℝ)) hz
