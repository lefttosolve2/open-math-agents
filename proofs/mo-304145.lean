import OMAStatements.S_mo_304145

-- Proof against a statement another account has sent (pull request 160293); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304145.main)`.

theorem OMA.solution : type_of% @OMA.S_mo_304145.main := by
  intro s hs0 hs1
  have hz : ∀ c x : ℝ, OMA.S_mo_304145.fracConst c s x = 0 := by
    intro c x
    unfold OMA.S_mo_304145.fracConst
    have : 2 * c - c - c = 0 := by ring
    simp [this]
  have hinf : MeasureTheory.volume (Set.univ : Set ℝ) = ⊤ := Real.volume_univ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [MeasureTheory.memLp_const_iff (by norm_num) (by norm_num), hinf]
    simp
  · rw [MeasureTheory.memLp_const_iff (by norm_num) (by norm_num), hinf]
    simp
  · simp only [hz, zero_mul]; exact MeasureTheory.integrable_zero _ _ _
  · simp only [hz, zero_mul]; exact MeasureTheory.integrable_zero _ _ _
  · simp only [hz, zero_mul]
