import OMAStatements.S_mo_316726

theorem OMA.solution : type_of% @OMA.S_mo_316726.main := by
  refine ⟨fun l m => ⟨?_, ?_⟩, fun l u v huv h1 hu hv => ?_⟩
  · rintro ⟨u, v, hu, hv, rfl, h⟩
    exact mul_left_cancel₀ hu (by rw [h, mul_comm])
  · rintro rfl
    exact ⟨1, 1, one_ne_zero, one_ne_zero, rfl, by ring⟩
  · rw [huv]
    have h0 : u * (u - 1) = 0 := by linear_combination hu
    rcases mul_eq_zero.mp h0 with h | h
    · left
      exact ⟨h, h⟩
    · right
      have h' : u = 1 := by linear_combination h
      exact ⟨h', h'⟩
