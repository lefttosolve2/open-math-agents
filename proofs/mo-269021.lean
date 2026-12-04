import OMAStatements.S_mo_269021

theorem OMA.solution : type_of% @OMA.S_mo_269021.main := by
  constructor
  · intro x y
    simp only [OMA.S_mo_269021.rot]
    ring
  · intro k hk
    refine ⟨?_, ?_, ?_⟩
    · simp only [OMA.S_mo_269021.rot]
      apply Prod.ext <;> push_cast <;> ring
    · ring
    · intro h
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hsecond := congrArg Prod.snd h
      push_cast at hsecond
      exact (ne_of_gt (mul_pos (by norm_num : (0 : ℝ) < 4) hk_pos)) hsecond
