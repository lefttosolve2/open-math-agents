import OMAStatements.S_oeis_a398795

theorem OMA.solution : type_of% @OMA.S_oeis_a398795.main := by
  refine ⟨?_, ⟨4, by decide⟩⟩
  intro q x y hxy
  have hmc : OMA.S_oeis_a398795.meanChange q x y = (1 + (q : ℚ)) / 4 * (y - x) := by
    unfold OMA.S_oeis_a398795.meanChange OMA.S_oeis_a398795.branch
    simp
    ring
  refine ⟨hmc, ?_⟩
  rw [hmc]
  have hsub : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  constructor
  · intro h
    have h1 : (1 + (q : ℚ)) / 4 = 1 := by
      have h2 : ((1 + (q : ℚ)) / 4 - 1) * (y - x) = 0 := by linarith
      rcases mul_eq_zero.mp h2 with h3 | h3
      · linarith
      · exact absurd h3 hsub
    have hq : (q : ℚ) = (3 : ℕ) := by push_cast; linarith
    exact Nat.cast_injective hq
  · rintro rfl
    norm_num
