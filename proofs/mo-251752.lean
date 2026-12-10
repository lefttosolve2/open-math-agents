import OMAStatements.S_mo_251752
theorem OMA.solution : type_of% @OMA.S_mo_251752.main := by
  refine ⟨?_, fun i _ => if i = 0 then 1 else 0, fun _ => 0, 1, 0, one_pos, fun i => continuous_const, continuous_const, by simp⟩
  intro k j X t ht L r hr a
  have haz : L a = 0 := by
    obtain h | rfl := hr
    · simp [L, a, h.symm]
    · simp [L, Fin.eq_zero j]
  exact ⟨fun i => by positivity, by simp [a], haz, fun b hb hs => haz ▸ intervalIntegral.integral_nonneg ht fun s _ => mul_nonneg (by linarith [Finset.sum_erase_add _ b (Finset.mem_univ j), hb j]) (by positivity)⟩
