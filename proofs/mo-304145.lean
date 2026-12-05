import OMAStatements.S_mo_304145

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_304145.main := by
  intro s hs hs1
  have hz : ∀ c x, OMA.S_mo_304145.fracConst c s x = 0 := by
    intro c x; unfold OMA.S_mo_304145.fracConst; rw [show 2 * c - c - c = 0 by ring]; simp
  have hnot : ∀ c : ℝ, c ≠ 0 → ¬ MemLp (fun _ : ℝ => c) 2 volume := by
    intro c hc h
    rw [memLp_const_iff (by norm_num) (by norm_num)] at h
    rcases h with h | h
    · exact hc h
    · simp at h
  refine ⟨hnot 1 one_ne_zero, hnot 2 two_ne_zero, ?_, ?_, ?_⟩
  · simp [hz]
  · simp [hz]
  · simp [hz]
