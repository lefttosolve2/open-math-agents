import OMAStatements.S_mo_316726
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_316726.main := by
  refine ⟨fun l m => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨u, v, hu, hv, hvu, h⟩
    rw [hvu] at h
    have h2 : u * l = u * m := by rw [h, mul_comm]
    exact mul_left_cancel₀ hu h2
  · intro h
    exact ⟨1, 1, one_ne_zero, one_ne_zero, rfl, by rw [h, one_mul, mul_one]⟩
  · intro l u v hvu _ hu2 _
    have h3 : u * (u - 1) = 0 := by linear_combination hu2
    rcases mul_eq_zero.mp h3 with h | h
    · left
      exact ⟨h, by rw [hvu, h]⟩
    · right
      have h4 : u = 1 := sub_eq_zero.mp h
      exact ⟨h4, by rw [hvu, h4]⟩
