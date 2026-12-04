import OMAStatements.S_mo_316726
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_316726.main := by
  refine ⟨fun l m => ⟨?_, ?_⟩, fun l u v h1 _ h3 h4 => ?_⟩
  · rintro ⟨u, v, hu, hv, rfl, h⟩
    exact mul_left_cancel₀ hv (by rw [h, mul_comm])
  · rintro rfl
    exact ⟨1, 1, one_ne_zero, one_ne_zero, rfl, by ring⟩
  · have hu : u * (u - 1) = 0 := by linear_combination h3
    rcases mul_eq_zero.mp hu with h | h
    · left
      exact ⟨h, h1.trans h⟩
    · right
      exact ⟨by linear_combination h, by rw [h1]; linear_combination h⟩
