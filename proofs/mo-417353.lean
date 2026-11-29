import OMAStatements.S_mo_417353
import Mathlib

open OMA.S_mo_417353 in
theorem OMA.solution : type_of% @OMA.S_mo_417353.main := by
  refine ⟨fun x => ?_, fun c h => ?_⟩
  · have h0 := Int.fract_nonneg x
    have h1 := Int.fract_lt_one x
    rw [abs_le]; constructor <;> linarith
  · have := h 0 le_rfl zero_le_one
    simp at this
    norm_num at this ⊢
    linarith [abs_nonneg (1/2 : ℝ)]
