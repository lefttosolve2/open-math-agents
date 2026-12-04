import OMAStatements.S_mo_185646

theorem OMA.solution : type_of% @OMA.S_mo_185646.main := by
  intro K _ d n f s t
  constructor
  · rintro ⟨hst, heq⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hst
    have hi' : s i - t i ≠ 0 := sub_ne_zero.mpr hi
    refine ⟨Pi.single i (s i - t i)⁻¹, heq, ?_⟩
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
    simp [inv_mul_cancel₀ hi']
  · rintro ⟨u, heq, hsum⟩
    refine ⟨fun h => ?_, heq⟩
    subst h
    simp at hsum
